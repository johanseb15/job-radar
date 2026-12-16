#!/usr/bin/env python3
"""Ciclo diario: busca ofertas, las registra en ofertas.csv y prepara postulaciones.

Uso (desde cualquier carpeta):
  python scripts/diario.py
  python scripts/diario.py --enviar --max 8
  python scripts/diario.py --palabras backend --dias 7 --anos-min 2   (filtros: ver buscar.py)
  python scripts/diario.py --test

Sin --enviar solo deja borradores .eml en postulaciones/<fecha>/ y un reporte.
Con --enviar manda por Gmail los mails de ofertas con ajuste alto o medio, hasta --max,
y marca la oferta como aplicada. Necesita EMAIL_USER y EMAIL_APP_PASSWORD en .env.

Reglas: registra ANTES de enviar, respeta duplicados, no toca LinkedIn/Indeed/Computrabajo,
y no manda nada a direcciones que no sean de contacto humano.
"""
import argparse
import datetime as dt
import json
import os
import pathlib
import re
import smtplib
import ssl
import subprocess
import sys
import tempfile
from email.message import EmailMessage
from urllib.parse import urlsplit

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import ofertas  # noqa: E402
from config import CONFIG, agregar_filtros, argumentos_de_filtro, cargar_env  # noqa: E402

RAIZ = pathlib.Path(__file__).resolve().parent.parent
POSTULACIONES = RAIZ / "postulaciones"
CV = {k: RAIZ / v for k, v in CONFIG["cv"].items()}
PERFIL = CONFIG["perfil"]
COMPETENCIAS = CONFIG["competencias"]
EVIDENCIAS = (
    ("experiencia_directa", 1.0),
    ("experiencia_transferible", 0.65),
    ("conocimientos_declarados", 0.45),
)
PUESTOS_SOPORTE = re.compile(
    r"\bhelp[\s-]?desk\b|\bmesa de ayuda\b|\bservice[\s-]?desk\b|"
    r"\bdesktop support\b|\bit support\b|\btechnical support\b|"
    r"\bapplication support\b|\bproduct support\b|\bit operations support\b|"
    r"\bsoporte (?:t[eé]cnico|de aplicaciones|de producto|de operaciones(?: de ti)?)\b",
    re.I,
)
REQUISITO_OBLIGATORIO = re.compile(
    r"\b(?:requisit\w*\s+(?:excluyent\w*|obligatori\w*)|must[\s-]?have|"
    r"required|requirements?|mandatory|essential|minimum(?:\s+requirement)?|"
    r"at least|al menos|m[ií]nimo)\b",
    re.I,
)
ADMINISTRACION_AVANZADA = re.compile(
    r"\b(?:administraci[oó]n|administration|administer\w*|administrator\w*|administrador\w*|"
    r"advanced|avanzad\w*)\b",
    re.I,
)
EXPERIENCIA_PROFESIONAL = re.compile(
    r"\b(?:experience|experiencia|professional|profesional|work(?:ing)?|laboral)\b",
    re.I,
)
ANOS_REQUERIDOS = re.compile(
    r"\b(\d+)\+?\s*(?:years?|a[nñ]os?)\b|\b(?:at least|minimum|al menos|m[ií]nimo)\s+(\d+)\s*(?:years?|a[nñ]os?)\b",
    re.I,
)
ES = re.compile(r"\b(de|la|el|los|las|que|para|con|buscamos|experiencia|conocimientos|requisitos|postul|sueldo)\b", re.I)
EN = re.compile(r"\b(the|and|you|we|with|experience|requirements|looking|apply|team|role)\b", re.I)
MAIL_NO = re.compile(r"^(no-?reply|donotreply|do-not-reply|privacy|legal|abuse|postmaster|webmaster|unsubscribe|news)@", re.I)
# Los agregadores publican su propio mail de soporte en el aviso: mandarles el CV no sirve.
AGREGADORES = ("remoterocketship.com", "remoteok.com", "himalayas.app", "remotive.com", "getonbrd.com",
               "greenhouse.io", "lever.co", "ashbyhq.com", "workable.com", "manatal.com", "careers-page.com")


def _coincide(texto, alias):
    return bool(re.search(rf"(?<!\w){re.escape(alias)}(?!\w)", texto, re.I))


def _analizar_ajuste(extracto, puesto=""):
    coincidencias = []
    for grupo, solidez in EVIDENCIAS:
        for competencia in COMPETENCIAS.get(grupo, []):
            if any(_coincide(extracto, alias) for alias in competencia["alias"]):
                coincidencias.append(
                    (competencia, grupo, competencia.get("solidez", solidez))
                )

    competencias_distintas = {}
    responsabilidades_distintas = {}
    tecnologias_distintas = {}
    for competencia, _, solidez in coincidencias:
        nombre = competencia["nombre"]
        competencias_distintas[nombre] = max(
            competencias_distintas.get(nombre, 0), solidez
        )
        if competencia["tipo"] == "responsabilidad":
            responsabilidades_distintas[nombre] = max(
                responsabilidades_distintas.get(nombre, 0), solidez
            )
        elif competencia["tipo"] == "herramienta":
            tecnologias_distintas[nombre] = max(
                tecnologias_distintas.get(nombre, 0), solidez
            )
    puntuacion_responsabilidades = min(
        45, 15 * sum(responsabilidades_distintas.values())
    )
    puntuacion_tecnologias = min(15, 5 * sum(tecnologias_distintas.values()))
    puntuacion_evidencia = (
        min(20, 20 * sum(competencias_distintas.values()) / len(competencias_distintas))
        if competencias_distintas else 0
    )

    if PUESTOS_SOPORTE.search(puesto):
        puntuacion_familia = 15
    else:
        puntuacion_familia = 0

    requisitos_pendientes = []
    anos_requeridos = []
    for clausula in re.split(r"[.;\n]+", extracto):
        if not REQUISITO_OBLIGATORIO.search(clausula):
            continue

        if EXPERIENCIA_PROFESIONAL.search(clausula):
            anos_requeridos.extend(
                int(grupo_a or grupo_b)
                for grupo_a, grupo_b in ANOS_REQUERIDOS.findall(clausula)
            )
        residuo = REQUISITO_OBLIGATORIO.sub(" ", clausula)
        residuo = ANOS_REQUERIDOS.sub(" ", residuo)
        requiere_experiencia = bool(
            EXPERIENCIA_PROFESIONAL.search(clausula)
            or ADMINISTRACION_AVANZADA.search(clausula)
        )
        experiencia_documentada = set()
        conocimiento_declarado = set()
        for grupo, _ in EVIDENCIAS:
            for competencia in COMPETENCIAS.get(grupo, []):
                alias_en_clausula = any(
                    _coincide(clausula, alias) for alias in competencia["alias"]
                )
                if not alias_en_clausula:
                    continue
                residuo = re.sub(
                    rf"(?<!\w)(?:{'|'.join(re.escape(a) for a in competencia['alias'])})(?!\w)",
                    " ",
                    residuo,
                    flags=re.I,
                )
                acreditada = any(
                    _coincide(extracto, alias) for alias in competencia["alias"]
                )
                if acreditada and grupo in {
                    "experiencia_directa", "experiencia_transferible"
                }:
                    experiencia_documentada.add(competencia["nombre"])
                elif acreditada and grupo == "conocimientos_declarados":
                    conocimiento_declarado.add(competencia["nombre"])

        sin_experiencia_profesional = conocimiento_declarado - experiencia_documentada
        if requiere_experiencia and sin_experiencia_profesional:
            requisitos_pendientes.append(
                f"Conocimiento declarado de {', '.join(sorted(sin_experiencia_profesional))}; "
                "experiencia profesional no documentada."
            )

        residuo = re.sub(
            r"\b(?:experience|experiencia|professional|profesional|work(?:ing)?|"
            r"laboral|administration|administraci[oó]n|administer\w*|administrator\w*|"
            r"advanced|avanzad\w*|knowledge|conocimientos?|familiarity|familiaridad|basic|"
            r"b[aá]sicos?|of|with|de|en|the|is|are|al menos|m[ií]nimo)\b",
            " ",
            residuo,
            flags=re.I,
        )
        residuo = re.sub(r"[\W\d_]+", " ", residuo).strip()
        if residuo:
            requisitos_pendientes.append(
                f"Experiencia no documentada: {residuo}."
            )

    anos_comparables = [
        ano for ano in anos_requeridos if ano <= COMPETENCIAS["anos_soporte"]
    ]
    anos_pendientes = [
        ano for ano in anos_requeridos if ano > COMPETENCIAS["anos_soporte"]
    ]
    anos_objetivo = max(anos_comparables, default=0)
    if anos_objetivo:
        puntuacion_experiencia = 5 * min(1, COMPETENCIAS["anos_soporte"] / anos_objetivo)
    elif anos_pendientes:
        requerido = max(anos_pendientes)
        puntuacion_experiencia = 5 * COMPETENCIAS["anos_soporte"] / requerido
        requisitos_pendientes.append(
            f"Requisito pendiente de verificación: {requerido} años requeridos; "
            f"el perfil documenta más de {COMPETENCIAS['anos_soporte']} años "
            f"y {COMPETENCIAS['anos_soporte']} es el piso conservador configurado."
        )
    else:
        puntuacion_experiencia = 5
    puntuacion = (
        puntuacion_responsabilidades + puntuacion_evidencia + puntuacion_familia
        + puntuacion_tecnologias + puntuacion_experiencia
    )
    if requisitos_pendientes:
        puntuacion = min(puntuacion, 74)

    nivel = "alto" if puntuacion >= 75 else "medio" if puntuacion >= 45 else "bajo"
    return nivel, requisitos_pendientes


def ajuste_de(extracto, puesto=""):
    return _analizar_ajuste(extracto, puesto)[0]


def idioma_de(texto):
    return "es" if len(ES.findall(texto)) > len(EN.findall(texto)) else "en"


def mails_utiles(lista, url=""):
    host = re.sub(r"^www\.", "", urlsplit(url or "").netloc.lower())
    utiles = []
    for mail in lista:
        dominio = mail.split("@", 1)[1].lower()
        if MAIL_NO.match(mail) or any(dominio == a or dominio.endswith("." + a) for a in AGREGADORES):
            continue
        if host and (dominio == host or dominio.endswith("." + host)):
            continue
        utiles.append(mail)
    return utiles


def construir_mail(destino, oferta):
    idioma = idioma_de(f"{oferta['puesto']} {oferta['extracto']}")
    datos = {**PERFIL, "puesto": oferta["puesto"], "empresa": oferta["empresa"]}
    asunto = CONFIG["mail"][f"asunto_{idioma}"].format(**datos)
    cuerpo = CONFIG["mail"][f"cuerpo_{idioma}"].format(**datos)
    mail = EmailMessage()
    mail["From"] = PERFIL["email"]
    mail["To"] = destino
    mail["Subject"] = asunto
    mail.set_content(cuerpo)
    cv = CV[idioma]
    if cv.exists():
        mail.add_attachment(cv.read_bytes(), maintype="application", subtype="pdf", filename=cv.name)
    return mail


def guardar_borrador(carpeta, oferta, destino):
    mail = construir_mail(destino, oferta)
    nombre = re.sub(r"[^A-Za-z0-9]+", "_", f"{oferta['empresa']}_{oferta['puesto']}")[:60].strip("_")
    ruta = carpeta / f"{nombre or 'postulacion'}.eml"
    ruta.write_bytes(bytes(mail))
    return ruta, mail


def enviar(mail, usuario, clave):
    with smtplib.SMTP_SSL("smtp.gmail.com", 465, context=ssl.create_default_context(), timeout=30) as s:
        s.login(usuario, clave)
        s.send_message(mail)


def buscar(detalle=False, extra=()):
    comando = [sys.executable, str(RAIZ / "scripts" / "buscar.py")] + (["--detalle"] if detalle else []) + list(extra)
    if detalle:
        salida = subprocess.run(comando, text=True, encoding="utf-8")
    else:
        salida = subprocess.run(comando, capture_output=True, text=True, encoding="utf-8")
        for linea in salida.stdout.splitlines():
            if linea.startswith("Revisadas"):
                print(linea)
        if salida.returncode != 0:
            print(salida.stderr[-1500:])
    salida.check_returncode()
    ruta = RAIZ / "candidatos.json"
    return ofertas.json.loads(ruta.read_text(encoding="utf-8")) if ruta.exists() else []


def main():
    for flujo in (sys.stdout, sys.stderr):
        flujo.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--enviar", action="store_true", help="manda los mails además de dejar borradores")
    parser.add_argument("--max", type=int, default=8, help="máximo de mails por corrida (por defecto 8)")
    parser.add_argument("--test", action="store_true", help="comprobación rápida sin buscar ni enviar")
    parser.add_argument("--detalle", action="store_true", help="muestra en vivo cada fuente que consulta la búsqueda")
    parser.add_argument("--sin-buscar", action="store_true", help="no busca; solo rearma el reporte y la cola desde ofertas.csv")
    agregar_filtros(parser)
    args = parser.parse_args()
    if args.test:
        return autocomprobacion()

    cargar_env()
    hoy = dt.date.today().isoformat()
    carpeta = POSTULACIONES / hoy
    try:
        candidatos = [] if args.sin_buscar else buscar(args.detalle, argumentos_de_filtro(args))
    except subprocess.CalledProcessError as error:
        print(f"La búsqueda falló (código {error.returncode}).", file=sys.stderr)
        return error.returncode
    print(f"Candidatas de buscar.py: {len(candidatos)}")

    filas = ofertas.leer(ofertas.CSV_DEFECTO)
    nuevas = []
    for c in candidatos:
        ajuste, requisitos_pendientes = _analizar_ajuste(
            c.get("extracto", ""), c.get("puesto", "")
        )
        extracto = c.get("extracto", "")
        notas = extracto[:1500]
        if requisitos_pendientes:
            notas += " | Pendiente de verificar: " + "; ".join(requisitos_pendientes)
        proximo_paso = (
            "Revisar y postular"
            if mails_utiles(c.get("emails") or [], c.get("url", ""))
            else "Aplicar en el link"
        )
        if requisitos_pendientes:
            proximo_paso = "Verificar requisito obligatorio: " + "; ".join(requisitos_pendientes)
        datos = {
            "fuente": c.get("fuente", ""), "empresa": c.get("empresa", ""), "puesto": c.get("puesto", ""),
            "ubicacion": c.get("ubicacion", ""), "modalidad": "Remoto", "url": c.get("url", ""),
            "ajuste": ajuste, "verificacion": "sin_verificar", "fecha_publicacion": c.get("fecha", ""),
            "notas": notas, "proximo_paso": proximo_paso,
        }
        resultado, detalle = ofertas.agregar(filas, datos)
        if resultado == "agregada":
            nuevas.append((c, datos))
        elif resultado == "invalida":
            print(f"INVALIDA: {detalle}")
    ofertas.escribir(ofertas.CSV_DEFECTO, filas)
    if nuevas:
        carpeta.mkdir(parents=True, exist_ok=True)
        archivo = carpeta / "textos.json"
        textos = json.loads(archivo.read_text(encoding="utf-8")) if archivo.exists() else {}
        textos.update({c.get("url", ""): c.get("extracto", "") for c, _ in nuevas if c.get("url")})
        archivo.write_text(json.dumps(textos, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"Registradas nuevas: {len(nuevas)}")

    usuario, clave = os.environ.get("EMAIL_USER", ""), os.environ.get("EMAIL_APP_PASSWORD", "")
    puede_enviar = bool(args.enviar and usuario and clave)
    if args.enviar and not puede_enviar:
        print("Falta EMAIL_USER o EMAIL_APP_PASSWORD en .env: quedan como borradores.")

    enviadas, borradores = [], []
    for c, datos in nuevas:
        destinos = mails_utiles(c.get("emails") or [], c.get("url", ""))
        if not destinos:
            continue
        carpeta.mkdir(parents=True, exist_ok=True)
        ruta, mail = guardar_borrador(carpeta, c, destinos[0])
        borradores.append((datos, destinos[0], ruta))
        fila, _ = ofertas.buscar_duplicado(filas, datos["url"])
        if fila:
            fila.update(contacto=destinos[0], proximo_paso=f"Borrador listo: {ruta.relative_to(RAIZ)}")
        if puede_enviar and datos["ajuste"] in {"alto", "medio"} and len(enviadas) < args.max:
            try:
                enviar(mail, usuario, clave)
            except Exception as error:
                print(f"ERROR al enviar a {destinos[0]}: {type(error).__name__}: {error}")
                continue
            enviadas.append((datos, destinos[0]))
            if fila:
                fila.update(estado="aplicada", contacto=destinos[0], postulada_el=hoy,
                            proximo_paso="Seguimiento a los 5-7 días hábiles", ultima_actualizacion=hoy)
    ofertas.escribir(ofertas.CSV_DEFECTO, filas)

    orden = {"alto": 0, "medio": 1, "bajo": 2, "": 3}
    cola = sorted((f for f in filas if f["estado"] == "nueva"), key=lambda f: orden.get(f["ajuste"], 3))
    con_mail = [f for f in cola if "@" in f.get("contacto", "")]
    sin_mail = [f for f in cola if "@" not in f.get("contacto", "")]
    aplicadas_hoy = [f for f in filas if f["estado"] == "aplicada" and f.get("postulada_el") == hoy]
    detalle = lambda f: f"- {f['empresa']} | {f['puesto']} ({f['ajuste'] or '-'}) | {f['ubicacion'][:40]}"

    reporte = [f"# Diario {hoy}", "",
               f"Cola pendiente: {len(cola)} ofertas (alto={sum(f['ajuste'] == 'alto' for f in cola)}).", ""]
    reporte.append(f"## Enviadas hoy ({len(aplicadas_hoy)})")
    reporte += [f"{detalle(f)} → {f['contacto']}" for f in aplicadas_hoy] or ["- ninguna"]
    reporte += ["", f"## Con email, revisar y enviar ({len(con_mail)})"]
    reporte += [f"{detalle(f)} → {f['contacto']} | {f.get('proximo_paso', '')}" for f in con_mail] or ["- ninguna"]
    reporte += ["", f"## Sin email, aplicar en el link ({len(sin_mail)})"]
    reporte += [f"{detalle(f)} | {f['url']}" for f in sin_mail] or ["- ninguna"]
    POSTULACIONES.mkdir(exist_ok=True)
    salida = POSTULACIONES / f"diario-{hoy}.md"
    salida.write_text("\n".join(reporte) + "\n", encoding="utf-8")
    print(f"Enviadas: {len(aplicadas_hoy)} | con email: {len(con_mail)} | sin email: {len(sin_mail)}")
    print(f"Reporte: {salida}")
    return 0


def autocomprobacion():
    escala = {"bajo": 0, "medio": 1, "alto": 2}
    soporte = "Windows Active Directory ServiceNow troubleshooting user support VPN"
    desarrollo = "React Node.js TypeScript NestJS PostgreSQL Docker"
    ajuste_soporte = ajuste_de(soporte, "Desktop Support")
    assert ajuste_soporte == "alto" and escala[ajuste_soporte] > escala[
        ajuste_de(desarrollo, "Full Stack Developer")
    ]
    assert ajuste_de("Windows", "Desktop Support") != "alto"
    oferta_linux = (
        "Requisito excluyente: administración avanzada de Linux. "
        "Responsabilidades: soporte a usuarios, resolución de incidentes, "
        "gestión de tickets y Active Directory."
    )
    ajuste_linux, pendientes_linux = _analizar_ajuste(
        oferta_linux, "Desktop Support"
    )
    assert ajuste_linux == "medio" and any(
        "linux" in pendiente.lower() for pendiente in pendientes_linux
    )
    assert idioma_de("Buscamos desarrollador con experiencia en Node") == "es"
    assert idioma_de("We are looking for a developer to join the team") == "en"
    assert mails_utiles(["no-reply@x.com", "jobs@acme.com"]) == ["jobs@acme.com"]
    assert mails_utiles(["support@remoterocketship.com"], "https://www.remoterocketship.com/company/x/jobs/y") == []
    assert mails_utiles(["rh@acme.com"], "https://www.remoterocketship.com/company/x") == ["rh@acme.com"]
    oferta = {"empresa": "Acme", "puesto": "Backend Developer", "extracto": "We are looking for Node"}
    with tempfile.TemporaryDirectory() as tmp:
        ruta, mail = guardar_borrador(pathlib.Path(tmp), oferta, "jobs@acme.com")
        assert ruta.exists() and mail["Subject"].startswith("Application:")
        if CV["en"].exists():
            assert any(p.get_filename() and p.get_filename().endswith(".pdf") for p in mail.iter_attachments())
    print("ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
