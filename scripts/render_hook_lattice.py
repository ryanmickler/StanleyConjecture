"""Check the hook lattice of the staircase triples, then draw it for C = 3.

Run python3 scripts/render_hook_lattice.py from the repository root.

The construction is that of Mickler, *Macdonald Littlewood-Richardson coefficients via
congruences* (unpublished manuscript wall_factorization_2.tex, version of 7 December 2026),
Lemma 2.18 (the core boxes), Definition 2.21 (the hook lattice) and Proposition 2.24 (the
lattice dictionary). Rows are counted from the bottom, starting at one, and columns from
the left, starting at one (French notation). The staircase triple for C is
(delta_C, (2, 1^(C-1)); delta_(C+1)), where delta_r = (r, r-1, ..., 1), and n = C + 1.

For C = 2, ..., 7 the script checks the following and stops if one fails.

* The core boxes of Lemma 2.18 are exactly the boxes of the three partitions: c_00 and
  c_ij (i >= j, i >= 1) in lambda, a_ji (i < j) in mu, and p, b_* and b_0, ..., b_(C-2)
  in nu.
* Write M_b = q^(a+1) t^l for a box b with arm a and leg l, so that 1 - M_b is its upper
  Macdonald hook. The n x n lattice has b_0 at (0, 0), c_ij at (i, j) for i >= j and
  i >= 1, and a_ji at (i, j) for i < j. Its monomials are M_(c_ij), M_(b_0) and
  (t/q M_(a_ji))^(-1). They equal z_i w_j with z_i = q^gamma_i t^(-tau_i) and
  w_j = q^(1 - gamma_j) t^rho_j, where the component V_i of the strip lies in column
  gamma_i and rows tau_i to rho_i. Hence their exponents form a matrix of tropical rank one.
  For the staircase triple M_ij = q^(i-j+1) t^(i-j).
* The pivot box p has M_p = (t/q)^(n-2) times the product of the z_i w_i.

The figure is typeset with pdfLaTeX in Latin Modern, with the ytableau cells of
notes/stanley_8_5/canonical_diagram/figures/figures.tex, and exported with Poppler.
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


def boxes(shape):
    return {(r, c) for r, length in enumerate(shape, 1) for c in range(1, length + 1)}


def monomial(shape, box):
    """The exponents of q and t in M_b = q^(a+1) t^l."""
    r, c = box
    arm = shape[r - 1] - c
    leg = sum(1 for length in shape[r:] if length >= c)
    return (arm + 1, leg)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def neg(v):
    return tuple(-x for x in v)


def staircase(C):
    """The core boxes of the staircase triple and the lattice of Definition 2.21."""
    n = C + 1
    mu, nu, lam = list(range(C, 0, -1)), [2] + [1] * (C - 1), list(range(n, 0, -1))
    # V_i is the single box in column i + 1 and row n - i.
    gamma = [i + 1 for i in range(n)]
    tau = rho = [n - i for i in range(n)]
    core = {("lambda", "c00"): (rho[0], gamma[0])}
    for i in range(1, n):
        for j in range(i + 1):
            core["lambda", f"c{i}{j}"] = (tau[i], gamma[j])
    for i, j in product(range(n), repeat=2):
        if i < j:
            core["mu", f"a{j}{i}"] = (rho[j], gamma[i])
    core["nu", "p"], core["nu", "b*"] = (1, 1), (1, 2)
    for i in range(C - 1):
        # b_i is the box of the first column with leg |V_0| - 1 + i = i.
        core["nu", f"b{i}"] = (len(nu) - i, 1)
    shapes = {"mu": mu, "nu": nu, "lambda": lam}
    for name, shape in shapes.items():
        placed = [box for (part, _), box in core.items() if part == name]
        assert sorted(placed) == sorted(boxes(shape)), name
    M = {(part, label): monomial(shapes[part], box) for (part, label), box in core.items()}
    z = [(gamma[i], -tau[i]) for i in range(n)]
    w = [(1 - gamma[j], rho[j]) for j in range(n)]
    lattice = {}
    for i, j in product(range(n), repeat=2):
        if (i, j) == (0, 0):
            lattice[i, j] = ("nu", "b0"), M["nu", "b0"]
        elif i >= j:
            lattice[i, j] = ("lambda", f"c{i}{j}"), M["lambda", f"c{i}{j}"]
        else:
            lattice[i, j] = ("mu", f"a{j}{i}"), neg(add((-1, 1), M["mu", f"a{j}{i}"]))
        assert lattice[i, j][1] == add(z[i], w[j]) == (i - j + 1, i - j), (C, i, j)
    for i, j, k, l in product(range(n), repeat=4):
        e = {key: value[1] for key, value in lattice.items()}
        assert add(e[i, j], e[k, l]) == add(e[i, l], e[k, j])
    pivot = add(*[(-1, 1)] * (n - 2), *[add(z[i], w[i]) for i in range(n)])
    assert M["nu", "p"] == pivot
    outside = {key for key in core} - {value[0] for value in lattice.values()}
    assert outside == {("lambda", "c00"), ("nu", "p"), ("nu", "b*")} | {
        ("nu", f"b{i}") for i in range(1, C - 1)}
    return shapes, core, lattice, outside


def tex_label(part, label):
    if label == "b*":
        return r"b_{*}"
    if label == "p":
        return "p"
    return f"{label[0]}_{{{label[1:]}}}"


def tableau(rows, size):
    """ytableau source from rows listed bottom to top, each a list of (entry, grey)."""
    lines = []
    for row in reversed(rows):
        lines.append(" & ".join((r"*(boxG)" if grey else "") + entry for entry, grey in row))
    return (r"{\ytableausetup{boxsize=" + size + r"}\begin{ytableau}" + r" \\ ".join(lines) +
            r"\end{ytableau}}")


def figure(C):
    """The staircase triple with its boxes labelled, and its lattice of boxes."""
    shapes, core, lattice, outside = staircase(C)
    n = C + 1
    drawn = {}
    for name, shape in shapes.items():
        label_at = {box: (part, label) for (part, label), box in core.items() if part == name}
        drawn[name] = tableau([[(r"\scriptstyle " + tex_label(*label_at[r, c]),
                                 label_at[r, c] in outside)
                                for c in range(1, length + 1)]
                               for r, length in enumerate(shape, 1)], "1.9em")
    grid = []
    # Row i of the matrix is drawn i rows below the top, as in Definition 2.21.
    for i in reversed(range(n)):
        row = []
        for j in range(n):
            part, label = lattice[i, j][0]
            name = r"\bar a_{" + label[1:] + "}" if part == "mu" else tex_label(part, label)
            row.append((r"\scriptstyle " + name, False))
        grid.append(row)
    return (r"$\displaystyle\frac{" + drawn["mu"] + r"\qquad" + drawn["nu"] + "}{" +
            drawn["lambda"] + r"}\qquad\longrightarrow\qquad" + tableau(grid, "1.9em") + "$")


PREAMBLE = r"""\documentclass[10pt]{amsart}
\usepackage{lmodern,amssymb,tikz}
\usepackage[centertableaux]{ytableau}
\definecolor{boxG}{RGB}{220,220,220}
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


def export(folder, name, title, desc):
    svg = folder / f"{name}.svg"
    subprocess.run(["pdftocairo", "-svg", folder / "lattice.pdf", svg], check=True)
    source = svg.read_text(encoding="utf8")
    _, _, width, height = map(float, ElementTree.fromstring(source).attrib["viewBox"].split())
    source = re.sub(r'width="[^"]+" height="[^"]+"',
                    f'width="{round(2 * width)}" height="{round(2 * height)}"', source, count=1)
    source = source.replace("<defs>", f"""<title>{escape(title)}</title>
<desc>{escape(desc)}</desc>
<rect width="100%" height="100%" fill="white"/>
<defs>""", 1)
    ElementTree.fromstring(source)
    (DOCS / svg.name).write_text(source, encoding="utf8")


def main():
    for C in range(2, 8):
        staircase(C)
    print("Checked the core boxes, the lattice monomials and the pivot for C = 2, ..., 7")
    tex = PREAMBLE + r"\plate{" + figure(3) + "}\n\\end{document}\n"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "lattice.tex").write_text(tex, encoding="utf8")
        subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                        "-halt-on-error", "lattice.tex"], cwd=folder, check=True,
                       stdout=subprocess.DEVNULL)
        export(folder, "hook-lattice", "The hook lattice of the staircase triple with C = 3",
               "The triple ((3,2,1),(2,1,1);(4,3,2,1)) drawn as mu and nu over lambda, with its "
               "boxes labelled, and the 4 by 4 matrix into which sixteen of its boxes are "
               "rearranged: b0 at the top left, the boxes c of lambda on and below the "
               "diagonal and the boxes a of mu above it. "
               "The four grey boxes c00, p, b* and b1 are not in the matrix.")
    print("Exported docs/hook-lattice.svg")


if __name__ == "__main__":
    main()
