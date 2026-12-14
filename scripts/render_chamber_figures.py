"""Check the C = 2 chamber data, then draw the chamber types and the wall figure.

Run python3 scripts/render_chamber_figures.py from the repository root.

The data are the six representative chambers of checks/chamber_fan_c2.json, one for each
orbit of the Weyl symmetry group, for the triple ((2,1),(2,1);(3,2,1)). The script first
checks the following facts against the recorded data and stops if one fails.

* For a chamber of type (i, sign, Gamma), each box of the cone over Gr(3,6) is a pair
  {S, S^c} of complementary 3-subsets. The six design vectors split the indices into two
  triples at S, and the triple that contains i, without i, labels the box by a pair {a, b}
  of the five other indices. The ten labels are distinct.
* Two boxes are joined in the Petersen graph when their labels are disjoint. The edges of
  Gamma are labels, and they form an independent set of this graph.
* Write X_F for the transversal obtained from the recorded top transversal X by switching
  the boxes in F. With e edges in Gamma, the recorded expansion is (7 - e) X, plus 2 X_{v}
  for every box v not in Gamma, plus 2 X_{N(g)} and X_{N[g]} for every g in Gamma, plus
  X_{u, v} for every edge uv of the graph obtained from the Petersen graph by replacing,
  for every g in Gamma, the three edges at g by the triangle on the neighbours N(g) of g.
* A wall x_a + x_b = 0 of a chamber, with a and b different from i, adds or removes the
  edge {a, b} of Gamma. On the other walls (|x_i| = |x_j|) the index changes. They join a
  triangle to a star with three edges, or two stars with four edges.
* The representatives without an edge and with one edge g have the same X. Their
  expansions differ only at transversals that agree with X outside g and its neighbours.
* The Weyl symmetry group (the 720 permutations of {0, ..., 5}, with or without the
  complement of 3-subsets) maps the chamber of a weight w with Stanley expansion s to the
  chamber of the transformed weight with the transformed expansion. For each of the 1440
  elements and each representative weight, the transformed weight is generic, X is the
  transversal on which the ten 3-subsets of the design of sign * d_i do not vanish, and the
  rule above gives the transformed expansion. The transformed weights have 912 different
  types, and the expansions are different for different types.

The figures are typeset with pdfLaTeX in Latin Modern and exported with Poppler, as in
scripts/render_stanley_honeycomb.py.
"""

from collections import Counter
from html import escape
from itertools import combinations, permutations
import json
import math
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "checks" / "chamber_fan_c2.json"
DOCS = ROOT / "docs"


def load():
    data = json.loads(DATA.read_text(encoding="utf8"))
    subsets = [tuple(s) for s in data["subsets"]]
    comp = {k: subsets.index(tuple(sorted(set(range(6)) - set(s)))) for k, s in enumerate(subsets)}
    boxes = sorted({tuple(sorted((k, comp[k]))) for k in range(20)})
    return data, boxes


def labels(data, boxes, i):
    """Label each box by the pair of indices other than i on the side of i (indices from 1)."""
    d = data["d_vectors"]
    for k in range(20):
        assert sorted(d[a][k] for a in range(6)) == [-1, -1, -1, 1, 1, 1]
    lab = {b: frozenset(a + 1 for a in range(6) if a != i and d[a][b[0]] == d[i][b[0]])
           for b in boxes}
    assert len(set(lab.values())) == 10 and all(len(v) == 2 for v in lab.values())
    return lab


def disjoint(u, v):
    return not (u & v)


def shape(gamma):
    """The isomorphism type of a graph with pairwise intersecting edges."""
    e = len(gamma)
    if e == 3 and not frozenset.intersection(*gamma):
        return "triangle"
    return ["none", "one", "path", "star3", "star4"][e]


def expansion_by_rule(vertices, gamma):
    e = len(gamma)
    rule = Counter({frozenset(): 7 - e})
    for v in vertices:
        if v not in gamma:
            rule[frozenset([v])] += 2
    edges = {frozenset((u, v)) for u, v in combinations(vertices, 2) if disjoint(u, v)}
    for g in gamma:
        nbrs = [v for v in vertices if disjoint(g, v)]
        edges -= {frozenset((g, n)) for n in nbrs}
        edges |= {frozenset(p) for p in combinations(nbrs, 2)}
        rule[frozenset(nbrs)] += 2
        rule[frozenset(nbrs + [g])] += 1
    for edge in edges:
        rule[edge] += 1
    return rule


def recorded_expansion(rep, boxes, lab):
    top = set(rep["type"]["X_vanishing"])
    out = Counter()
    for vanishing, mult in rep["cycle"]:
        van = set(vanishing)
        out[frozenset(lab[b] for b in boxes if (b[0] in van) != (b[0] in top))] += mult
    return out


def check(data, boxes):
    """Return the wall counts between the types and the number of chambers of each type."""
    reps = {r["id"]: r for r in data["orbits"]}
    kind = {}
    for r in reps.values():
        t = r["type"]
        lab = labels(data, boxes, t["i"] - 1)
        gamma = {frozenset(e) for e in t["gamma"]}
        assert all(not disjoint(a, b) for a, b in combinations(gamma, 2))
        assert expansion_by_rule(list(lab.values()), gamma) == recorded_expansion(r, boxes, lab)
        kind[r["id"]] = shape(gamma)
    walls, index_walls, chambers = Counter(), Counter(), {}
    for r in reps.values():
        t = r["type"]
        gamma = {frozenset(e) for e in t["gamma"]}
        chambers[kind[r["id"]]] = 1440 // r["stab"]
        for facet, nbr in zip(t["facets_x"], r["neighbours"]):
            m = re.fullmatch(r"x(\d)\+x(\d) [<>] 0", facet)
            if m and t["i"] not in (int(m[1]), int(m[2])):
                toggled = gamma ^ {frozenset((int(m[1]), int(m[2])))}
                assert shape(toggled) == kind[nbr], (facet, r["id"])
                walls[kind[r["id"]], kind[nbr]] += 1
            else:
                # A wall |x_i| = |x_j| on which the index of the largest |x| changes.
                assert m or re.fullmatch(r"x\d < x\d", facet), facet
                assert {kind[r["id"]], kind[nbr]} in ({"triangle", "star3"}, {"star4"}), facet
                index_walls[kind[r["id"]], kind[nbr]] += 1
    for w in (walls, index_walls):
        for (a, b), n in w.items():
            assert chambers[a] * n == chambers[b] * w[b, a]
    assert not walls["triangle", "star3"] and not walls["star3", "triangle"]
    # The wall between the representatives without an edge and with one edge.
    p, q = reps[next(k for k, v in kind.items() if v == "none")], reps[
        next(k for k, v in kind.items() if v == "one")]
    assert p["type"]["i"] == q["type"]["i"] and set(p["type"]["X_vanishing"]) == set(
        q["type"]["X_vanishing"])
    lab = labels(data, boxes, p["type"]["i"] - 1)
    g = frozenset(q["type"]["gamma"][0])
    near = {g} | {v for v in lab.values() if disjoint(g, v)}
    diff = recorded_expansion(p, boxes, lab)
    diff.subtract(recorded_expansion(q, boxes, lab))
    assert all(f <= near for f, n in diff.items() if n)
    assert sum(1 for n in diff.values() if n) == 10 and sum(diff.values()) == 0
    return walls, index_walls, chambers, sorted(lab.values(), key=sorted), g, p["type"]["i"]


def chamber_type(data, w):
    """The type (i, sign, Gamma) of a frame weight (i from 0, edges from 1), or None."""
    d = data["d_vectors"]
    x = [sum(d[a][k] * w[k] for k in range(20)) for a in range(6)]
    size = [abs(v) for v in x]
    if any(x[a] + x[b] == 0 for a, b in combinations(range(6), 2)) or \
            size.count(max(size)) != 1:
        return None
    i = size.index(max(size))
    sign = 1 if x[i] > 0 else -1
    gamma = frozenset(frozenset((a + 1, b + 1)) for a, b in combinations(range(6), 2)
                      if i not in (a, b) and sign * (x[a] + x[b]) > 0)
    return i, sign, gamma


def check_orbits(data, boxes):
    """Check the rule in every chamber reached from a representative by the symmetry group."""
    subsets = [frozenset(s) for s in data["subsets"]]
    index = {s: k for k, s in enumerate(subsets)}
    full = frozenset(range(6))
    d = data["d_vectors"]
    sums = {}
    for p in permutations(range(6)):
        for dual in (False, True):
            g = [index[full - image if dual else image]
                 for s in subsets for image in [frozenset(p[a] for a in s)]]
            for r in data["orbits"]:
                w = [0] * 20
                for k in range(20):
                    w[g[k]] = r["weight20"][k]
                t = chamber_type(data, w)
                assert t is not None
                i, sign, gamma = t
                top = {k for k in range(20) if sign * d[i][k] == -1}
                lab = labels(data, boxes, i)
                image, switched = {}, Counter()
                for vanishing, mult in r["cycle"]:
                    van = frozenset(g[k] for k in vanishing)
                    image[van] = mult
                    switched[frozenset(lab[b] for b in boxes if (b[0] in van) != (b[0] in top))] += mult
                assert expansion_by_rule(list(lab.values()), gamma) == switched
                assert sums.setdefault(t, image) == image
    assert len(sums) == 912
    assert len({frozenset(s.items()) for s in sums.values()}) == 912
    return len(sums)


# Pentagon positions for the canonical graph of each type: 0 at the top, then clockwise.
TYPES = {
    "none": [], "one": [(0, 1)], "path": [(0, 1), (0, 4)], "triangle": [(0, 1), (0, 4), (1, 4)],
    "star3": [(0, 1), (0, 4), (0, 2)], "star4": [(0, 1), (0, 2), (0, 3), (0, 4)],
}
PLACE = {"none": (0, 0), "one": (2.7, 0), "path": (5.4, 0), "triangle": (8.1, 1.25),
         "star3": (8.1, -1.25), "star4": (10.8, -1.25)}
PAIRS = [("none", "one"), ("one", "path"), ("path", "triangle"), ("path", "star3"),
         ("star3", "star4")]


def pentagon(r=0.42):
    return [(r * math.cos(math.radians(90 - 72 * k)), r * math.sin(math.radians(90 - 72 * k)))
            for k in range(5)]


def types_figure(walls, index_walls, chambers):
    pts = pentagon()
    out = [r"\begin{tikzpicture}[every node/.style={font=\footnotesize}]"]
    for e in range(5):
        out.append(rf"\node at ({2.7 * e},2.95) {{$e={e}$}};")
    for name, (x, y) in PLACE.items():
        out.append(rf"\node[circle,minimum size=1.25cm,inner sep=0] ({name}) at ({x},{y}) {{}};")
        for a, b in TYPES[name]:
            (ax, ay), (bx, by) = pts[a], pts[b]
            out.append(rf"\draw[line width=.8pt] ({x + ax:.3f},{y + ay:.3f})--({x + bx:.3f},{y + by:.3f});")
        for px, py in pts:
            out.append(rf"\fill ({x + px:.3f},{y + py:.3f}) circle (1.5pt);")
        side = "above=1pt] at ({0}.north" if name == "triangle" else "below=1pt] at ({0}.south"
        out.append(rf"\node[{side.format(name)}) {{${chambers[name]}$}};")
    for a, b in PAIRS:
        out.append(rf"\draw[gray] ({a})--({b}) node[pos=.2,auto,black] {{${walls[a, b]}$}}"
                   rf" node[pos=.8,auto,black] {{${walls[b, a]}$}};")
    out.append(r"\draw[gray,dashed] (triangle)--(star3) "
               rf"node[pos=.2,auto,black] {{${index_walls['triangle', 'star3']}$}}"
               rf" node[pos=.8,auto,black] {{${index_walls['star3', 'triangle']}$}};")
    out.append(r"\draw[gray,dashed] (star4) edge[loop right,looseness=5,min distance=8mm] "
               rf"node[right,black] {{${index_walls['star4', 'star4']}$}} (star4);")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out)


def petersen_layout(vertices, g):
    """Put g at the top of the outer five-cycle, with the inner pentagram inside."""
    others = sorted((v for v in vertices if v != g), key=sorted)
    outer = next([g, *rest] for rest in permutations(others, 4)
                 if all(disjoint(a, b) for a, b in zip([g, *rest], [*rest, g])))
    inner = {o: next(v for v in vertices if v not in outer and disjoint(o, v)) for o in outer}
    pos = {}
    for k, o in enumerate(outer):
        ang = math.radians(90 - 72 * k)
        pos[o] = (1.7 * math.cos(ang), 1.7 * math.sin(ang), ang, "out")
        pos[inner[o]] = (0.8 * math.cos(ang), 0.8 * math.sin(ang), ang, "in")
    return pos


def segment_distance(p, a, b):
    (px, py), (ax, ay), (bx, by) = p, a, b
    dx, dy = bx - ax, by - ay
    t = max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy)))
    return math.hypot(px - ax - t * dx, py - ay - t * dy)


def label_positions(vertices, pos, g):
    """Outer labels go outward. Each inner label goes where it is furthest from every edge
    drawn in either panel, so that both panels use the same positions."""
    segs = [frozenset((u, v)) for u, v in combinations(vertices, 2) if disjoint(u, v)]
    nbrs = [v for v in vertices if disjoint(g, v)]
    segs += [frozenset(p) for p in combinations(nbrs, 2)]
    segs = [tuple(pos[w][:2] for w in e) for e in segs]
    out = {}
    for v in vertices:
        x, y, ang, ring = pos[v]
        if ring == "out":
            out[v] = (x + 0.36 * math.cos(ang), y + 0.36 * math.sin(ang))
            continue
        cands = [(x + 0.3 * math.cos(ang + math.radians(d)), y + 0.3 * math.sin(ang + math.radians(d)))
                 for d in range(0, 360, 5)]
        out[v] = max(cands, key=lambda c: min(segment_distance(c, a, b) for a, b in segs))
    return out


def petersen_panel(vertices, pos, labels_at, dx, gamma, title):
    name = lambda v: "".join(map(str, sorted(v)))
    edges = {frozenset((u, v)) for u, v in combinations(vertices, 2) if disjoint(u, v)}
    removed, added = set(), set()
    for g in gamma:
        nbrs = [v for v in vertices if disjoint(g, v)]
        removed |= {frozenset((g, n)) for n in nbrs}
        added |= {frozenset(p) for p in combinations(nbrs, 2)}
    out = [rf"\node at ({dx},2.45) {{{title}}};"]
    for ed in sorted(edges | added, key=lambda s: sorted(map(sorted, s))):
        u, v = sorted(ed, key=sorted)
        style = ("dashed,gray" if ed in removed else
                 "line width=1.2pt" if ed in added else "line width=.6pt")
        out.append(rf"\draw[{style}] ({dx + pos[u][0]:.3f},{pos[u][1]:.3f})--"
                   rf"({dx + pos[v][0]:.3f},{pos[v][1]:.3f});")
    for v in vertices:
        x, y, ang, ring = pos[v]
        fill = "black" if v in gamma else "white"
        out.append(rf"\filldraw[fill={fill},draw=black] ({dx + x:.3f},{y:.3f}) circle (2.4pt);")
        lx, ly = labels_at[v]
        out.append(rf"\node at ({dx + lx:.3f},{ly:.3f}) {{${name(v)}$}};")
    return out


def wall_figure(vertices, g):
    pos = petersen_layout(vertices, g)
    out = [r"\begin{tikzpicture}[every node/.style={font=\footnotesize}]"]
    labels_at = label_positions(vertices, pos, g)
    out += petersen_panel(vertices, pos, labels_at, 0, set(), r"$\Gamma=\varnothing$")
    gname = "".join(map(str, sorted(g)))
    out += petersen_panel(vertices, pos, labels_at, 5, {g}, rf"$\Gamma=\{{{gname}\}}$")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out)


PREAMBLE = r"""\documentclass[10pt]{amsart}
\usepackage{lmodern,amssymb,tikz}
\usetikzlibrary{positioning}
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


def export(folder, page, name, title, desc):
    svg = folder / f"{name}.svg"
    subprocess.run(["pdftocairo", "-svg", "-f", str(page), "-l", str(page),
                    folder / "chambers.pdf", svg], check=True)
    source = svg.read_text(encoding="utf8")
    root = ElementTree.fromstring(source)
    _, _, width, height = map(float, root.attrib["viewBox"].split())
    source = re.sub(r'width="[^"]+" height="[^"]+"',
                    f'width="{round(2 * width)}" height="{round(2 * height)}"', source, count=1)
    source = source.replace("<defs>", f"""<title>{escape(title)}</title>
<desc>{escape(desc)}</desc>
<rect width="100%" height="100%" fill="white"/>
<defs>""", 1)
    ElementTree.fromstring(source)
    (DOCS / svg.name).write_text(source, encoding="utf8")


def main():
    data, boxes = load()
    walls, index_walls, chambers, vertices, g, i = check(data, boxes)
    print("Checked the six recorded chambers:", dict(chambers), "(total", sum(chambers.values()), ")")
    print("Checked the rule in the chambers of", check_orbits(data, boxes),
          "types reached from the six by the 1440 symmetries")
    print("Walls per chamber that add or remove an edge:",
          {f"{a}->{b}": n for (a, b), n in sorted(walls.items())})
    print("Walls per chamber that change the index:",
          {f"{a}->{b}": n for (a, b), n in sorted(index_walls.items())})
    tex = PREAMBLE + "\\plate{" + types_figure(walls, index_walls, chambers) + "}\n\\plate{" + \
        wall_figure(vertices, g) + "}\n\\end{document}\n"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "chambers.tex").write_text(tex, encoding="utf8")
        subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                        "-halt-on-error", "chambers.tex"], cwd=folder, check=True,
                       stdout=subprocess.DEVNULL)
        export(folder, 1, "chamber-types", "The six types of chambers for C = 2 and their walls",
               "Six graphs on five points, by number of edges: none, one edge, a path, a triangle, "
               "a star with three edges and a star with four edges. Grey lines join types that "
               "share walls; the number at each end is the number of walls of one chamber of "
               "that type. The number below each graph is the number of chambers of that type.")
        export(folder, 2, "chamber-wall", "The Petersen graph on the ten boxes and the wall "
               f"at the box {''.join(map(str, sorted(g)))}",
               "Two copies of the Petersen graph whose vertices are the ten pairs of the five "
               f"indices other than {i}. In the second copy the vertex "
               f"{''.join(map(str, sorted(g)))} is filled, its three edges are dashed and the "
               "triangle on its three neighbours is drawn thick.")
    print("Exported docs/chamber-types.svg and docs/chamber-wall.svg")


if __name__ == "__main__":
    main()
