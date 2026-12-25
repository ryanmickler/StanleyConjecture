"""Check the two seven-parameter window families of T_star, then draw them.

Run python3 scripts/render_window_family.py from the repository root.

The families are those of Mickler, *Hidden Structure of Jack Littlewood-Richardson
Coefficients*, arXiv:2605.10608v1, Eq. (25), p. 8. Their root is the triple
T_star = ((2,1),(2,1);(3,2,1)). The first family adds the row block r_2 and the second
the column block n_4; the other six parameters m_1, m_2, m_3, n_1, n_2 and r_1 are common
to both. Lean states them as the two branches of windowShape in
StanleyConj/S6MicklerWindows.lean.

Each diagram below is drawn as in the paper, in French notation, with rows listed from the
bottom. A row labelled by a parameter stands for that many rows, and a column labelled by a
parameter for that many columns. The cells a_i, b_i and c_i are the boxes of T_star. The
other cells have the hook choice U or L of the window factor, except the grey cells, which
have no factor.

For every choice of the parameters in {0, 1, 2}, the script expands the diagrams and checks
that the partitions agree with the row blocks listed in
notes/stanley_sums/petersen_triple.md, which are those of windowShape, and that |mu| + |nu| = |lambda|. It also checks that the member of the first
family with every parameter equal to 1 is ((4,4,3,2,2,1),(2,1,1,1,1);(5,5,3,3,3,1,1,1)).
It stops if a check fails.

The figure is typeset with pdfLaTeX in Latin Modern with ytableau and the colours of the
paper, and exported with Poppler.
"""

from html import escape
from itertools import product
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
PARAMETERS = ("m1", "m2", "m3", "n1", "n2", "r1", "r2", "n4")


def S(label):
    return ("S", label)


U, L, G = ("U", None), ("L", None), ("G", None)

# Each diagram is (rows, column blocks). A row is (row block or None, cells), listed from the
# bottom row up; column blocks maps a column, counted from one, to its parameter.
EXTRA_ROWS = {
    "mu": ([("r2", [L, L, L, L]), (None, [S("a_2"), L, S("a_3"), L]), ("m2", [U, G, U]),
            ("r1", [L, L]), (None, [S("a_1"), L]), ("m1", [U])], {2: "n1", 4: "n2"}),
    "nu": ([(None, [S("b_2"), S("b_3")]), ("r2", [L]), ("r1", [L]), (None, [S("b_1")]),
            ("m3", [U])], {}),
    "lambda": ([(None, [S("c_4"), L, S("c_5"), L, S("c_6")]), ("r2", [L, L, L, L, L]),
                ("m2", [U, G, U]), (None, [S("c_2"), L, S("c_3")]), ("r1", [L, L, L]),
                ("m1", [U]), ("m3", [U]), (None, [S("c_1")])], {2: "n1", 4: "n2"}),
}
EXTRA_COLUMNS = {
    "mu": ([(None, [S("a_2"), L, S("a_3"), L]), ("m2", [U, G, U]), ("r1", [L, L]),
            (None, [S("a_1"), L]), ("m1", [U])], {2: "n1", 4: "n2"}),
    "nu": ([(None, [S("b_2"), S("b_3"), L]), ("r1", [L]), (None, [S("b_1")]), ("m3", [U])],
           {3: "n4"}),
    "lambda": ([(None, [S("c_4"), L, S("c_5"), L, L, S("c_6")]), ("m2", [U, G, U]),
                (None, [S("c_2"), L, S("c_3")]), ("r1", [L, L, L]), ("m1", [U]), ("m3", [U]),
                (None, [S("c_1")])], {2: "n1", 4: "n2", 5: "n4"}),
}


def expand(diagram, p):
    """The partition drawn by a schematic diagram at the parameters p."""
    rows, columns = diagram
    shape = []
    for block, cells in rows:
        width = sum(p[columns[j]] if j in columns else 1 for j in range(1, len(cells) + 1))
        shape += [width] * (p[block] if block else 1)
    assert shape == sorted(shape, reverse=True), shape
    return [x for x in shape if x]


def table(p):
    """The row blocks of the Petersen note, from windowShape in S6MicklerWindows.lean."""
    m1, m2, m3, n1, n2, r1, r2, n4 = (p[k] for k in PARAMETERS)
    assert r2 * n4 == 0
    w, d = n1 + n2 + 2, n1 + 2
    return {"mu": [w] * (r2 + 1) + [d] * m2 + [d - 1] * (r1 + 1) + [1] * m1,
            "nu": [2 + n4] + [1] * (r2 + r1 + 1 + m3),
            "lambda": [w + n4 + 1] * (r2 + 1) + [d] * (m2 + r1 + 1) + [1] * (m1 + m3 + 1)}


def check():
    count = 0
    for values in product(range(3), repeat=7):
        for family, extra in ((EXTRA_ROWS, "r2"), (EXTRA_COLUMNS, "n4")):
            p = dict(zip(PARAMETERS[:6], values[:6]), r2=0, n4=0)
            p[extra] = values[6]
            shapes = {name: expand(diagram, p) for name, diagram in family.items()}
            assert shapes == table(p), (extra, p)
            assert sum(shapes["mu"]) + sum(shapes["nu"]) == sum(shapes["lambda"])
            count += 1
    ones = dict.fromkeys(PARAMETERS, 1) | {"n4": 0}
    assert [expand(EXTRA_ROWS[k], ones) for k in ("mu", "nu", "lambda")] == [
        [4, 4, 3, 2, 2, 1], [2, 1, 1, 1, 1], [5, 5, 3, 3, 3, 1, 1, 1]]
    return count


TEX_PARAMETER = {k: f"{k[0]}_{k[1]}" for k in PARAMETERS}


def cell(kind, label):
    if kind == "S":
        return r"*(boxS)\scriptstyle " + label
    if kind == "G":
        return r"*(boxG)"
    return f"*(box{kind})" + r"\scriptstyle\mathrm{" + kind + "}"


def tableau(diagram):
    rows, columns = diagram
    width = max(len(cells) for _, cells in rows)
    lines = []
    for block, cells in reversed(rows):
        left = r"\none[" + TEX_PARAMETER[block] + r"\,]" if block else r"\none"
        lines.append(" & ".join([left] + [cell(*c) for c in cells]))
    lines.append(" & ".join([r"\none"] + [r"\none[" + TEX_PARAMETER[columns[j]] + "]"
                                          if j in columns else r"\none"
                                          for j in range(1, width + 1)]))
    return r"\begin{ytableau}" + r" \\ ".join(lines) + r"\end{ytableau}"


def window(family):
    return (r"\frac{" + tableau(family["mu"]) + r"\quad " + tableau(family["nu"]) + "}{" +
            tableau(family["lambda"]) + "}")


PREAMBLE = r"""\documentclass[10pt]{amsart}
\usepackage{lmodern,amssymb,tikz}
\usepackage[centertableaux]{ytableau}
\definecolor{boxL}{RGB}{153,211,80}
\definecolor{boxU}{RGB}{80,153,211}
\definecolor{boxS}{RGB}{236,216,167}
\definecolor{boxG}{RGB}{240,240,240}
\ytableausetup{boxsize=1.6em}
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

TITLE = "The two seven-parameter window families of the Petersen triple"
DESC = ("Two window factors, each drawn as mu and nu over lambda in French notation. Labels "
        "at the left of a row give the number of rows it stands for, and labels under a "
        "column the number of columns. The sand cells a1 to a3, b1 to b3 and c1 to c6 are "
        "the boxes of ((2,1),(2,1);(3,2,1)). Blue cells have the hook choice U, green cells "
        "L, and the grey cells have no factor. The first family has the extra row block r2 "
        "and the second the extra column block n4.")


def main():
    print(f"Checked the expanded shapes of both families at {check()} parameter choices")
    tex = (PREAMBLE + r"\plate{$\displaystyle" + window(EXTRA_ROWS) + r"\qquad\qquad" +
           window(EXTRA_COLUMNS) + "$}\n\\end{document}\n")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "family.tex").write_text(tex, encoding="utf8")
        subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                        "-halt-on-error", "family.tex"], cwd=folder, check=True,
                       stdout=subprocess.DEVNULL)
        svg = folder / "window-families.svg"
        subprocess.run(["pdftocairo", "-svg", folder / "family.pdf", svg], check=True)
        source = svg.read_text(encoding="utf8")
        _, _, width, height = map(float,
                                  ElementTree.fromstring(source).attrib["viewBox"].split())
        source = re.sub(r'width="[^"]+" height="[^"]+"',
                        f'width="{round(2 * width)}" height="{round(2 * height)}"', source,
                        count=1)
        source = source.replace("<defs>", f"""<title>{escape(TITLE)}</title>
<desc>{escape(DESC)}</desc>
<rect width="100%" height="100%" fill="white"/>
<defs>""", 1)
        ElementTree.fromstring(source)
        (DOCS / svg.name).write_text(source, encoding="utf8")
    print("Exported docs/window-families.svg")


if __name__ == "__main__":
    main()
