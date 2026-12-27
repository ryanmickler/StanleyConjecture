"""Check and draw the two figures of HIGHLIGHTS.md.

Run python3 scripts/render_guide_figures.py from the repository root.

stanley-diagram.svg shows a Stanley diagram of ((1),(2);(2,1)). The script checks that it has
weight zero and that its Jack value is 2 alpha^3 (alpha + 2), the integral Jack pairing of the
triple, that its Macdonald value is (1-q)^2 (1-t)^2 (1-q^2) (1-q t^2), and that it is the
diagram that the honeycomb rule gives.

petersen.svg shows the Petersen graph and the reference diagram of Mickler's 26-term sum. The
script reads the vertices and the edges from hsPaperBoxNames and hsThetaList in
StanleyConj/S6StanleySumsData.lean and checks that the graph has fifteen edges, is regular of
degree three and has no cycle of length three or four. It checks the hook choices of the
reference diagram, and which boxes each vertex flips, against petersenBoxStates in
StanleyConj/S6DirectStanleySum.lean. It then checks that the 26 terms, with coefficients 7, -2
and 1, add up to 6 alpha^4 (2 + alpha)(1 + 2 alpha)(2 + 11 alpha + 2 alpha^2).

The diagrams are in French notation: rows are listed from the bottom, and the leg of a box
counts the boxes above it. The value of a diagram takes the opposite hook at each box of the
output. The figures are typeset with pdfLaTeX in Latin Modern, with the colours of
notes/stanley_8_5/canonical_diagram/figures/figures.tex, and exported with Poppler.
"""

from ast import literal_eval
from collections import Counter
from html import escape
from itertools import combinations
from math import cos, pi, sin
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree

from stanley_honeycomb_pair import diagram as canonical_diagram
from stanley_tableau_hooks import _triangle

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
OPPOSITE = {"U": "L", "L": "U"}

# A diagram lists (row lengths, hook choices row by row from the bottom) for mu, nu and lambda.
EXAMPLE = [((1,), "L"), ((2,), "UL"), ((2, 1), "ULL")]

REFERENCE = [((2, 1), "UUU"), ((2, 1), "UUU"), ((3, 2, 1), "UULULU")]
NAMES = [["a2", "a3", "a1"], ["b2", "b3", "b1"], ["c4", "c5", "c6", "c2", "c3", "c1"]]
TRIPLE_FLIP = {"b3": "b3~", "c1": "b3~", "c6": "b3~"}
OUTER = ["c4", "c5", "a1", "b3~", "c2"]


def boxes(shape):
    return [(i, j) for i, width in enumerate(shape) for j in range(width)]


def powers(shape, box, choice):
    """Exponents (x, y) of the hook x alpha + y, or 1 - q^x t^y."""
    i, j = box
    arm, leg = shape[i] - 1 - j, sum(width > j for width in shape[i + 1:])
    return (arm + 1, leg) if choice == "U" else (arm, leg + 1)


def factors(diagram):
    return [powers(shape, box, OPPOSITE[choice] if k == 2 else choice)
            for k, (shape, choices) in enumerate(diagram)
            for box, choice in zip(boxes(shape), choices)]


def weight(diagram):
    mu, nu, lam = (choices.count("L") for _, choices in diagram)
    return mu + nu - lam


def times(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def jack(hooks):
    """Coefficients of the product of the hooks x alpha + y, in increasing powers of alpha."""
    value = [1]
    for x, y in hooks:
        value = times(value, [y, x])
    return value


def lean(name, path):
    source = (ROOT / "StanleyConj" / path).read_text(encoding="utf8")
    return re.search(rf"def {name}\b[^\n]*:=\s*\n?\s*(!?\[.*?\])\n\n", source, re.S)[1]


def flip(diagram, vertices):
    return [(shape, "".join(OPPOSITE[c] if TRIPLE_FLIP.get(n, n) in vertices else c
                            for n, c in zip(names, choices)))
            for names, (shape, choices) in zip(NAMES, diagram)]


def check():
    assert weight(EXAMPLE) == 0
    assert jack(factors(EXAMPLE)) == [0, 0, 0, 4, 2, 0, 0]
    assert Counter(factors(EXAMPLE)) == Counter({(1, 0): 2, (0, 1): 2, (2, 0): 1, (1, 2): 1})
    # The Littlewood-Richardson filling of (2,1)/(1), rows from the bottom, 0 for a box of mu.
    assert canonical_diagram(_triangle([[0, 1], [1]])) == {
        (side, i, j): choice for side, (shape, choices) in enumerate(EXAMPLE)
        for (i, j), choice in zip(boxes(shape), choices)}

    vertices = literal_eval(lean("hsPaperBoxNames", "S6StanleySumsData.lean"))
    edges = [{vertices[i], vertices[j]}
             for i, j in literal_eval(lean("hsThetaList", "S6StanleySumsData.lean"))]
    near = {v: {w for e in edges if v in e for w in e - {v}} for v in vertices}
    assert len(vertices) == 10 and len(edges) == 15
    assert all(len(near[v]) == 3 for v in vertices)
    assert all(len(near[v] & near[w]) == (0 if {v, w} in edges else 1)
               for v, w in combinations(vertices, 2))

    states = lean("petersenBoxStates", "S6DirectStanleySum.lean")
    states = literal_eval(re.sub(r"\.([UL])", r"'\1'", states.lstrip("!")))
    for names, (_, choices), row in zip(NAMES, REFERENCE, states):
        assert [(vertices.index(TRIPLE_FLIP.get(n, n)), c)
                for n, c in zip(names, choices)] == row

    total = [0] * 13
    for coefficient, sets in ((7, [set()]), (-2, [{v} for v in vertices]), (1, edges)):
        for chosen in sets:
            for i, c in enumerate(jack(factors(flip(REFERENCE, chosen)))):
                total[i] += coefficient * c
    target = [0, 0, 0, 0, 6]
    for p in ([2, 1], [1, 2], [2, 11, 2]):
        target = times(target, p)
    assert total == target + [0] * (13 - len(target))
    return edges


def tableau(shape, choices, names=None, at=(0, 0)):
    """TikZ cells with the hook choices, and the names of the boxes above them if given."""
    lines = []
    for k, ((i, j), choice) in enumerate(zip(boxes(shape), choices)):
        x, y = at[0] + j, at[1] + i
        lines.append(rf"\filldraw[fill=box{choice}] ({x},{y}) rectangle +(1,1);")
        if names:
            label = f"{names[k][0]}_{names[k][1]}"
            lines.append(rf"\node[font=\footnotesize] at ({x + .5},{y + .68}) {{${label}$}};")
            lines.append(rf"\node[font=\scriptsize] at ({x + .5},{y + .28}) {{{choice}}};")
        else:
            lines.append(rf"\node[font=\footnotesize] at ({x + .5},{y + .5}) {{{choice}}};")
    return "\n".join(lines)


def example_figure():
    (mu, nu, lam) = EXAMPLE
    return "\n".join([
        r"\begin{tikzpicture}[x=1.55em,y=1.55em,line width=.4pt]",
        r"\node[anchor=east] at (-.35,0) {$D\;=$};",
        tableau(*mu, at=(0, .3)), tableau(*nu, at=(2, .3)),
        r"\draw (-.15,0) -- (4.15,0);",
        tableau(*lam, at=(1, -2.3)),
        r"\end{tikzpicture}"])


def petersen_figure(edges):
    near = {v: {w for e in edges if v in e for w in e - {v}} for v in OUTER}
    position = {}
    for k, v in enumerate(OUTER):
        angle = pi / 2 + 2 * pi * k / 5
        (inner,) = near[v] - set(OUTER)
        for name, radius in ((v, 3.1), (inner, 1.55)):
            position[name] = (radius * cos(angle), radius * sin(angle))
    lines = [r"\begin{tikzpicture}[x=1.95em,y=1.95em,line width=.4pt,",
             r"  vertex/.style={circle,draw,fill=white,inner sep=0pt,minimum size=1.75em,"
             r"font=\footnotesize}]"]
    for e in edges:
        (a, b), (c, d) = (position[v] for v in sorted(e))
        lines.append(rf"\draw ({a:.3f},{b:.3f}) -- ({c:.3f},{d:.3f});")
    for name, (x, y) in position.items():
        label = r"\tilde b_3" if name == "b3~" else f"{name[0]}_{name[1]}"
        lines.append(rf"\node[vertex] at ({x:.3f},{y:.3f}) {{${label}$}};")
    mu, nu, lam = REFERENCE
    lines += [r"\node[anchor=east] at (6.05,.35) {$D_\varnothing\;=$};",
              tableau(*mu, NAMES[0], at=(6.35, .65)), tableau(*nu, NAMES[1], at=(9.35, .65)),
              r"\draw (6.2,.35) -- (11.5,.35);",
              tableau(*lam, NAMES[2], at=(7.35, -2.95)),
              r"\end{tikzpicture}"]
    return "\n".join(lines)


PREAMBLE = r"""\documentclass[10pt]{amsart}
\usepackage{lmodern,amssymb,tikz}
\definecolor{boxL}{RGB}{153,211,80}
\definecolor{boxU}{RGB}{80,153,211}
\newsavebox{\panel}
\newcommand{\plate}[1]{%
  \begingroup
  \sbox{\panel}{#1}%
  \pdfhorigin=2pt \pdfvorigin=2pt
  \pdfpagewidth=\dimexpr\wd\panel+4pt\relax
  \pdfpageheight=\dimexpr\ht\panel+\dp\panel+4pt\relax
  \shipout\box\panel
  \endgroup}
\begin{document}
"""

FIGURES = [
    ("stanley-diagram", "A Stanley diagram of ((1),(2);(2,1))",
     "The inputs (1) and (2) are drawn above a line and the output (2,1) below it, in French "
     "notation. The input (1) has the hook choice L. The input (2) has U and then L. The output "
     "has U and then L in its bottom row and L above."),
    ("petersen", "The Petersen graph and the reference diagram of the 26-term sum",
     "At the left is the Petersen graph with outer vertices c4, c5, a1, b3 with a tilde and c2 "
     "and inner vertices c3, b1, a2, b2 and a3. At the right is the reference diagram, with two "
     "inputs (2,1) above a line and the output (3,2,1) below it. Every box has the hook choice "
     "U except c3 and c6, which have L."),
]


def main():
    edges = check()
    print("Checked the example, the Petersen graph, the reference diagram and the 26-term sum")
    pages = [example_figure(), petersen_figure(edges)]
    tex = PREAMBLE + "\n".join(rf"\plate{{{page}}}" for page in pages) + "\n\\end{document}\n"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "guide.tex").write_text(tex, encoding="utf8")
        subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                        "-halt-on-error", "guide.tex"], cwd=folder, check=True,
                       stdout=subprocess.DEVNULL)
        for number, (name, title, desc) in enumerate(FIGURES, 1):
            svg = folder / f"{name}.svg"
            subprocess.run(["pdftocairo", "-svg", "-f", str(number), "-l", str(number),
                            folder / "guide.pdf", svg], check=True)
            source = svg.read_text(encoding="utf8")
            _, _, width, height = map(float,
                                      ElementTree.fromstring(source).attrib["viewBox"].split())
            source = re.sub(r'width="[^"]+" height="[^"]+"',
                            f'width="{round(2 * width)}" height="{round(2 * height)}"', source,
                            count=1)
            source = source.replace("<defs>", f"""<title>{escape(title)}</title>
<desc>{escape(desc)}</desc>
<rect width="100%" height="100%" fill="white"/>
<defs>""", 1)
            ElementTree.fromstring(source)
            (DOCS / svg.name).write_text(source, encoding="utf8")
            print(f"Exported docs/{svg.name}")


if __name__ == "__main__":
    main()
