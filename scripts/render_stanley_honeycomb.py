"""Typeset the honeycomb figures with pdfLaTeX, then export each page with Poppler.

Run python3 scripts/render_stanley_honeycomb.py from the repository root.
The SVGs include glyph outlines so that viewing them needs no TeX installation.
Use --fonts to refresh the inline WOFF subsets in the offline reader. This
optional step needs fontTools and the Latin Modern OpenType fonts from TeX Live.
"""

import argparse
import base64
from html import escape
from io import BytesIO
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree


FIGURES = (Path(__file__).resolve().parents[1] / "notes" / "stanley_8_5" / "canonical_diagram"
           / "figures")


def export_page(folder, number, name, description):
    """Keep the TeX aspect ratio and give the standalone display a white ground."""
    svg = folder / (name + ".svg")
    subprocess.run(["pdftocairo", "-svg", "-f", str(number), "-l", str(number),
                    folder / "figures.pdf", svg], check=True)
    source = svg.read_text(encoding="utf8")
    root = ElementTree.fromstring(source)
    _, _, width, height = map(float, root.attrib["viewBox"].split())
    source = re.sub(r'width="[^"]+" height="[^"]+"',
                    f'width="{round(3 * width)}" height="{round(3 * height)}"', source, count=1)
    source = source.replace("<defs>", f"""<title>{escape(name.capitalize())}</title>
<desc>{escape(description)}</desc>
<rect width="100%" height="100%" fill="white"/>
<defs>""", 1)
    ElementTree.fromstring(source)
    (FIGURES / svg.name).write_text(source, encoding="utf8")


def font_face(filename, name, characters):
    """Make a renamed document subset while preserving the font's copyright."""
    from fontTools import subset
    from fontTools.ttLib import TTFont

    path = subprocess.check_output(["kpsewhich", filename], text=True).strip()
    font = TTFont(path, recalcTimestamp=False)
    options = subset.Options()
    options.drop_tables.extend(["MATH", "FFTM"])
    sub = subset.Subsetter(options)
    sub.populate(text=characters)
    sub.subset(font)
    for record in font["name"].names:
        if record.nameID in (1, 3, 4, 6):
            record.string = name.encode(record.getEncoding())
    cff = font["CFF "].cff
    cff.fontNames[0] = name
    cff[0].FamilyName = cff[0].FullName = name
    font.flavor = "woff"
    buf = BytesIO()
    font.save(buf)
    data = base64.b64encode(buf.getvalue()).decode("ascii")
    return f"@font-face{{font-family:{name};src:url(data:font/woff;base64,{data}) format('woff')}}"


def reader_fonts():
    """Keep the reader offline, including mathematical italics and hook letters."""
    page = FIGURES.parent / "explorer.html"
    head, rest = page.read_text(encoding="utf8").split("/* Embedded fonts */")
    _, tail = rest.split("/* End fonts */")
    chars = "".join(map(chr, range(32, 127))) + "𝑖𝑗𝑎ℓ𝑥𝑦𝑧𝑛𝑞𝑡𝛼𝜇𝜈𝜆𝑫𝑇𝐸𝐻·−∶→↦"
    faces = [font_face("latinmodern-math.otf", "DiagramText", chars),
             font_face("lmroman5-regular.otf", "DiagramHooks", "LU")]
    css = "\n".join(["/* Embedded fonts */", *faces, " /* End fonts */"])
    page.write_text(head + css + tail, encoding="utf8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fonts", action="store_true")
    args = parser.parse_args()
    tex = FIGURES / "figures.tex"
    plates = re.findall(r"^\\plate\{(\w+)\}\{([^}]+)\}", tex.read_text(encoding="utf8"), re.M)
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                        "-halt-on-error", tex], cwd=folder, check=True)
        for page, (name, description) in enumerate(plates, 1):
            export_page(folder, page, name, description)
    print("Exported", len(plates), "honeycomb figures")
    if args.fonts:
        reader_fonts()


if __name__ == "__main__":
    main()
