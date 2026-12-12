#!/usr/bin/env python3
"""Write StanleyConj/S6StanleySumsData.lean and StanleyConj/S6MacStanleySumsData.lean from the data
files checks/chamber_fan_c2.json, checks/chamber_kpoly_c2.json and checks/hidden_structure_sum.json.

From the repository root, run python3 -I tools/gen_c2_stanley_data.py

Provenance of the data. The three JSON files are byte-identical copies, made on 9 December 2026, of
the files of the same names in stanley/hidden_structure_2/code/ of the worktree blissful-wu-bcf352
(the proof-worker session, branch claude/blissful-wu-bcf352):

  chamber_fan_c2.json        SHA-256 3faf4fc6aa5d1ff72bca95aaa2ada9e70a5c596fa29597f18a90aaa303646eda
                             committed there in 45544bb; written by positivity_chamber_fan_c2.py
                             (Sage, exact over QQ): the chambers of the Pluecker frame at
                             ((2,1),(2,1);(3,2,1)), one chamber of each of the six orbits of the
                             geometric Weyl group, with a weight in it (weight20), the reduced
                             Groebner basis for a term order refining that weight with the terms of
                             the initial forms marked, the type, and the Stanley expansion (cycle);
  chamber_kpoly_c2.json      SHA-256 1ef8b9dfea5d3da5046709c8adbfda27e1b7e5787def6067cfe39467ae2d12b5
                             uncommitted there; written by positivity_chamber_kpoly_c2.py: the
                             expansion of the K-polynomial of the limit of each chamber type for the
                             frame torus in products of the hooks 1 - T_b and 1 - T_b / c (orbit 5
                             only; the other five have none);
  hidden_structure_sum.json  SHA-256 4b1fb46b6158276182c61a35808d18a7d775c2f4568f020c6b420cf30f7760d4
                             uncommitted there; written by chamber_fan_c2_hidden_structure_check.py:
                             the two chambers whose Stanley sum is the sum (eq:721sum) of
                             stanley/arxiv/final.tex under a bijection of the paper's ten boxes with
                             the ten boxes of the frame.

The script checks the SHA-256 sums and refuses to write when they differ. It checks the data before
writing, and writes nothing by hand: every coordinate, vector, transversal, value, form,
coefficient, word and edge in the two Lean files comes from the JSON files, except the map from
the ten boxes of the frame to the cells of ((2,1),(2,1);(3,2,1)), which comes from
wall_factorization_2.tex (Lemma lem:stairembed, l. 1066; Definition def:hooklattice, l. 1165; main
checkout, version of 9 December 2026) and is checked here against the hook lengths of the data.

Checks (each is an assert):
 * the coordinates: key `subsets` is the list of the 3-subsets of {0..5} in lexicographic order; the
   coordinate of YCoord 3 with `plSet` equal to the k-th subset (the labelling of S6Defs.lean, which
   is reproduced here) is entry k of `c2CoordList` (rechecked in Lean by `decide`);
 * key `upper` has one subset of each complementary pair;
 * the six vectors d_i have entries +-1, are odd under the complement, and sum to 0 at every
   coordinate;
 * every orbit: weight20 is a frame weight; the type (i, sign, Gamma) of the data file is the one
   computed from weight20 by the rule of `chamberType` (largest |x_i| at one index, Gamma the pairs
   {a, b} of other indices with sign * (x_a + x_b) > 0); Gamma has no two disjoint edges; every
   transversal of `cycle` has one coordinate of every box; the values sum to 42; the value at X
   is 7 - (number of edges); the orbit size 1440 / stab and the shape of Gamma are those of the
   table of the brief;
 * the Groebner basis of orbit 5: 52 elements, each homogeneous for the total degree and for the
   weights of the torus of GL_6; the marked terms are exactly the terms of lowest weight20-degree;
   every initial form (the sum of the marked terms) is homogeneous for the frame grading frameWt
   (rechecked in Lean by `decide`);
 * the transport p_S = eps m * z m (eps of S6Wedge.lean, reproduced here): at random points
   z_m = eps m * p_(plSet m), p the 3 x 3 minors of a random integer 6 x 3 matrix, z satisfies the
   equations of `Yset 3` of UnionGerm.lean (A = adj(B) / b_p, a_p = -det(B) / b_p^2), and every
   element of the Groebner basis vanishes at p; so the transported elements vanish on Yset 3;
 * the twelve chambers of the orbit of orbit 5 under the geometric Weyl group (permutations of
   {0..5} and the complement): 12 different Stanley sums, each with value 7 at one transversal X,
   value 2 at the ten transversals that differ from X in one box, value 1 at fifteen transversals
   that differ from X in two boxes, and the fifteen pairs of boxes form a 3-regular graph of girth
   5 on the ten boxes (the Petersen graph);
 * chamber_kpoly_c2.json: orbit 5 has 26 terms, which are the 26 transversals of the cycle of
   orbit 5; shift_boxes are the boxes with L in X; power_of_c_taken_out is 0; every coefficient is
   -c^6 (-1)^d phi_d(s) s^(-(n_L - 5)) at c = s^(-2) (check (1) of chamber_kpoly_c2_check.py);
 * the box map: the hook length of the cell of every box is the hook length of the data file;
 * the 27-term sum of wall_factorization_2.tex, Example ex:C2: the 25 admissible lattice diagrams
   of chamber_kpoly_c2_check.py, part (5), and P_U, P_L; the diagram of Definition def:fulldiagram
   (observers c_00 and b_* in state U) equals the diagram of the transversal of part (5) under the
   box map; the weights are those of Lemma lem:fullweights and of the table of ex:C2; the counts
   1, 10, 16 and the sums 2 and 0 of the example;
 * hidden_structure_sum.json: match 0 is the image of the cycle of orbit 5 under its element
   (sigma, complement), and the sum of the paper (7 at X, 2 at a single flip, 1 at the double flip
   of an edge of Theta), read through bijection 0 of match 0, is key `sum` of match 0.
"""

import hashlib
import itertools
import json
import os
import random
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CHECKS = os.path.join(ROOT, "checks")
SRC_FAN = os.path.join(CHECKS, "chamber_fan_c2.json")
SRC_KPOLY = os.path.join(CHECKS, "chamber_kpoly_c2.json")
SRC_HS = os.path.join(CHECKS, "hidden_structure_sum.json")
OUT_SUMS = os.path.join(ROOT, "StanleyConj", "S6StanleySumsData.lean")
OUT_MAC = os.path.join(ROOT, "StanleyConj", "S6MacStanleySumsData.lean")

SHA256 = {
    SRC_FAN: "3faf4fc6aa5d1ff72bca95aaa2ada9e70a5c596fa29597f18a90aaa303646eda",
    SRC_KPOLY: "1ef8b9dfea5d3da5046709c8adbfda27e1b7e5787def6067cfe39467ae2d12b5",
    SRC_HS: "4b1fb46b6158276182c61a35808d18a7d775c2f4568f020c6b420cf30f7760d4",
}


def sha256(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


# ---------------------------------------------------------------- the coordinates of YCoord 3

def plset(name):
    """plSet of S6Defs.lean, for a coordinate given as ('ap',), ('A', i, j), ('B', j, i), ('Bp',)."""
    if name[0] == "ap":
        return frozenset({0, 1, 2})
    if name[0] == "A":
        _, i, j = name
        return frozenset(({0, 1, 2} - {i}) | {3 + j})
    if name[0] == "B":
        _, j, i = name
        return frozenset(set(range(6)) - (({0, 1, 2} - {i}) | {3 + j}))
    return frozenset({3, 4, 5})


ALL_COORDS = ([("ap",)] + [("A", i, j) for i in range(3) for j in range(3)] +
              [("B", j, i) for j in range(3) for i in range(3)] + [("Bp",)])


def lean_coord(name):
    if name[0] == "ap":
        return ".ap"
    if name[0] == "A":
        return ".c (.A %d %d)" % (name[1], name[2])
    if name[0] == "B":
        return ".c (.B %d %d)" % (name[1], name[2])
    return ".c .Bp"


def eps(name):
    """eps of S6Wedge.lean: -1 on a_p, (-1)^i on A_ij, (-1)^j on B_ji, 1 on b_p."""
    if name[0] == "ap":
        return -1
    if name[0] == "A":
        return (-1) ** name[1]
    if name[0] == "B":
        return (-1) ** name[1]
    return 1


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def adj3(m):
    """adjugate: adj(m)[i][j] = (-1)^(i+j) * minor(m; row j, column i)."""
    out = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != j]
            cols = [c for c in range(3) if c != i]
            mn = m[rows[0]][cols[0]] * m[rows[1]][cols[1]] - m[rows[0]][cols[1]] * m[rows[1]][cols[0]]
            out[i][j] = (-1) ** (i + j) * mn
    return out


def finset_term(elems):
    elems = sorted(elems)
    return "{" + ", ".join(str(x) for x in elems) + "}" if elems else "∅"


def parse_claurent(s):
    """'-1 c^5 - 5 c^6 - 1 c^7' -> {5: -1, 6: -5, 7: -1}"""
    out = {}
    for term in s.replace("- ", "+ -").split(" + "):
        term = term.strip()
        if term in ("", "0"):
            continue
        m = re.match(r"^(-?\s*\d+) c\^(-?\d+)$", term)
        assert m, term
        out[int(m.group(2))] = out.get(int(m.group(2)), 0) + int(m.group(1).replace(" ", ""))
    return out


# Laurent polynomials in s: dict exponent -> Fraction
def lp_mul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] = out.get(i + j, 0) + x * y
    return {k: v for k, v in out.items() if v != 0}


def lp_add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def main():
    for path, h in SHA256.items():
        got = sha256(path)
        if got != h:
            sys.exit("SHA-256 of %s is %s, expected %s; refusing to write" % (path, got, h))
    with open(SRC_FAN) as fh:
        fan = json.load(fh)
    with open(SRC_KPOLY) as fh:
        kp = json.load(fh)
    with open(SRC_HS) as fh:
        hs = json.load(fh)

    # ------------------------------------------------------------ coordinates and boxes
    SUBS = [tuple(s) for s in fan["subsets"]]
    assert SUBS == [tuple(c) for c in itertools.combinations(range(6), 3)]
    IDX = {S: k for k, S in enumerate(SUBS)}
    COMP = [IDX[tuple(sorted(set(range(6)) - set(S)))] for S in SUBS]
    by_set = {plset(n): n for n in ALL_COORDS}
    assert len(by_set) == 20
    NAME = [by_set[frozenset(S)] for S in SUBS]          # data index -> coordinate
    UPPER = [IDX[tuple(S)] for S in fan["upper"]]
    assert len(UPPER) == 10 and sorted(set(UPPER) | {COMP[u] for u in UPPER}) == list(range(20))
    IS_UPPER = [k in UPPER for k in range(20)]
    BOX = {}                                               # coordinate -> (box, True if upper)
    for b, u in enumerate(UPPER):
        BOX[u] = (b, True)
        BOX[COMP[u]] = (b, False)

    # ------------------------------------------------------------ d-vectors
    DV = fan["d_vectors"]
    assert len(DV) == 6 and all(len(d) == 20 for d in DV)
    for d in DV:
        assert all(x in (1, -1) for x in d)
        assert all(d[COMP[k]] == -d[k] for k in range(20))
    assert all(sum(DV[i][k] for i in range(6)) == 0 for k in range(20))

    def xc(w):
        return [sum(DV[i][k] * w[k] for k in range(20)) for i in range(6)]

    def ctype(w):
        x = xc(w)
        mx = max(abs(v) for v in x)
        arg = [i for i in range(6) if abs(x[i]) == mx]
        assert len(arg) == 1, x
        i = arg[0]
        assert x[i] != 0
        sg = 1 if x[i] > 0 else -1
        others = [a for a in range(6) if a != i]
        gam = [(a, b) for a in others for b in others if a < b and sg * (x[a] + x[b]) > 0]
        assert all(x[a] + x[b] != 0 for a in range(6) for b in range(6) if a != b)
        return i, sg, gam

    def transversal(van):
        return len(van) == 10 and all((k in van) != (COMP[k] in van) for k in range(20))

    # ------------------------------------------------------------ the six orbits, in the order of the brief's table
    orbits = {o["id"]: o for o in fan["orbits"]}
    assert sorted(orbits) == list(range(6)) and fan["complete"]

    def shape(gam):
        n = len(gam)
        if n == 0:
            return "no edge"
        if n == 1:
            return "one edge"
        deg = {}
        for a, b in gam:
            deg[a] = deg.get(a, 0) + 1
            deg[b] = deg.get(b, 0) + 1
        if n == 2:
            return "path with two edges"
        if n == 3 and sorted(deg.values()) == [2, 2, 2]:
            return "triangle"
        if max(deg.values()) == n:
            return {3: "star with three edges", 4: "star with four edges"}[n]
        raise ValueError(gam)

    TABLE = [("no edge", 7, 26, 12), ("one edge", 6, 27, 120), ("path with two edges", 5, 28, 360),
             ("triangle", 4, 29, 120), ("star with three edges", 4, 29, 240),
             ("star with four edges", 3, 30, 60)]
    order = []
    info = {}
    for oid, o in orbits.items():
        w = o["weight20"]
        assert len(set(w[k] + w[COMP[k]] for k in range(20))) == 1, "weight20 is not a frame weight"
        i, sg, gam = ctype(w)
        t = o["type"]
        assert t["i"] == i + 1 and t["sign"] == sg
        assert sorted(tuple(e) for e in t["gamma"]) == [(a + 1, b + 1) for a, b in gam]
        for e1 in gam:
            for e2 in gam:
                assert e1 == e2 or set(e1) & set(e2), "two disjoint edges"
        cyc = o["cycle"]
        assert all(transversal(set(van)) for van, m in cyc)
        assert len(set(frozenset(van) for van, m in cyc)) == len(cyc)
        assert sum(m for van, m in cyc) == 42
        X = frozenset(t["X_vanishing"])
        vals = {frozenset(van): m for van, m in cyc}
        assert vals[X] == 7 - len(gam) == t["m"]
        info[oid] = (i, sg, gam, shape(gam))
    for name, mX, ntr, size in TABLE:
        oid = [k for k in orbits if info[k][3] == name]
        assert len(oid) == 1, name
        oid = oid[0]
        o = orbits[oid]
        assert len(o["cycle"]) == ntr and 1440 // o["stab"] == size and 1440 % o["stab"] == 0
        assert {frozenset(v): m for v, m in o["cycle"]}[frozenset(o["type"]["X_vanishing"])] == mX
        order.append(oid)
    assert order[0] == 5 and orbits[5]["petersen"]

    # ------------------------------------------------------------ the representative chamber without an edge
    o5 = orbits[5]
    w5 = o5["weight20"]
    shift = -min(w5)
    w0 = [x + shift for x in w5]
    assert min(w0) == 0
    kappa0 = w0[0] + w0[COMP[0]]
    assert all(w0[k] + w0[COMP[k]] == kappa0 for k in range(20))

    gb = o5["groebner_basis"]
    assert len(gb) == 52
    PLWT = [[1 if a in S else 0 for a in range(6)] for S in SUBS]

    def frame_wt(mono):
        c = sum(1 for k in mono if not IS_UPPER[k])
        t = [sum(1 for k in mono if k == u) - sum(1 for k in mono if k == COMP[u]) for u in UPPER]
        return (c, tuple(t))

    init_forms = []
    for g in gb:
        degs = set(len(vs) for co, vs, ini in g)
        assert len(degs) == 1, "not homogeneous for the total degree"
        gl6 = set(tuple(sum(PLWT[k][a] for k in vs) for a in range(6)) for co, vs, ini in g)
        assert len(gl6) == 1, "not homogeneous for the torus of GL_6"
        wd = [sum(w5[k] for k in vs) for co, vs, ini in g]
        low = min(wd)
        assert [ini for co, vs, ini in g] == [x == low for x in wd], "marked terms are not the lowest"
        form = [(int(co), sorted(vs)) for co, vs, ini in g if ini]
        assert all(Fraction(co).denominator == 1 for co, vs, ini in g)
        fw = set(frame_wt(vs) for co, vs in form)
        assert len(fw) == 1, "an initial form is not homogeneous for frameWt"
        init_forms.append(form)

    # the transport p_S = eps m * z m, against Yset 3 of UnionGerm.lean
    rnd = random.Random(20261209)
    npts = 0
    while npts < 25:
        v = [[rnd.randrange(-9, 10) for _ in range(3)] for _ in range(6)]
        p = [det3([v[a] for a in S]) for S in SUBS]
        if p[IDX[(3, 4, 5)]] == 0:
            continue
        z = {}
        for k in range(20):
            z[NAME[k]] = Fraction(eps(NAME[k]) * p[k])
        bp = z[("Bp",)]
        matB = [[z[("B", j, i)] for i in range(3)] for j in range(3)]     # matBY z j i = z (B j i)
        ad = adj3(matB)
        for i in range(3):
            for j in range(3):
                assert z[("A", i, j)] == ad[i][j] / bp, "z is not on Yset 3"
        assert z[("ap",)] == -det3(matB) / bp ** 2, "z is not on Yset 3"
        for g in gb:
            val = 0
            for co, vs, ini in g:
                term = int(co)
                for k in vs:
                    term *= p[k]
                val += term
            assert val == 0, "an element of the Groebner basis does not vanish on the Pluecker point"
        npts += 1

    # ------------------------------------------------------------ the twelve chambers without an edge
    def perm_of_sigma(sig):
        return tuple(IDX[tuple(sorted(sig[i] for i in S))] for S in SUBS)

    base = {frozenset(van): m for van, m in o5["cycle"]}
    X5 = frozenset(o5["type"]["X_vanishing"])
    cham = {}
    for sig in itertools.permutations(range(6)):
        for fl in (False, True):
            pm = perm_of_sigma(sig)
            if fl:
                pm = tuple(COMP[x] for x in pm)
            img = frozenset((frozenset(pm[k] for k in van), m) for van, m in base.items())
            cham.setdefault(img, (sig, fl))
    assert len(cham) == 12

    def word_of(van):
        return "".join("U" if UPPER[b] in van else "L" for b in range(10))

    def van_of(word):
        return frozenset(UPPER[b] if word[b] == "U" else COMP[UPPER[b]] for b in range(10))

    def flipped_boxes(van, X):
        return sorted(BOX[k][0] for k in van - X)

    def girth(nv, edges):
        adj = {a: set() for a in range(nv)}
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        best = None
        for s in range(nv):
            dist = {s: 0}
            par = {s: None}
            queue = [s]
            for x in queue:
                for y in adj[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        par[y] = x
                        queue.append(y)
                    elif par[x] != y:
                        cyc = dist[x] + dist[y] + 1
                        best = cyc if best is None else min(best, cyc)
        return best

    chambers = []
    for img in cham:
        vals = dict(img)
        X = [van for van, m in vals.items() if m == 7]
        assert len(X) == 1
        X = X[0]
        singles = sorted(flipped_boxes(van, X) for van, m in vals.items() if m == 2)
        assert singles == [[b] for b in range(10)]
        doubles = sorted(tuple(flipped_boxes(van, X)) for van, m in vals.items() if m == 1)
        assert len(doubles) == 15 and all(len(e) == 2 for e in doubles)
        assert sorted(vals.values()) == [1] * 15 + [2] * 10 + [7]
        deg = [sum(1 for e in doubles if b in e) for b in range(10)]
        assert deg == [3] * 10 and girth(10, doubles) == 5, "not the Petersen graph"
        chambers.append((word_of(X), doubles, img == frozenset(base.items())))
    # the representative first, then the others in the order of their words
    chambers.sort(key=lambda c: (not c[2], c[0]))
    assert chambers[0][2] and van_of(chambers[0][0]) == X5

    # ------------------------------------------------------------ chamber_kpoly_c2.json
    assert kp["hook_lengths"] == [3, 5, 3, 1, 3, 1, 3, 1, 1, 1]
    korb = {o["orbit"]: o for o in kp["orbits"]}
    assert sorted(korb) == list(range(6))
    assert all(korb[k]["expansion"] is None for k in range(5))
    k5 = korb[5]
    assert k5["power_of_c_taken_out"] == 0
    assert len(k5["expansion"]) == 26
    xw = word_of(X5)
    assert k5["shift_boxes"] == [b for b in range(10) if xw[b] == "L"]
    psi = [(wd, parse_claurent(cs)) for wd, cs in k5["expansion"]]
    assert set(van_of(wd) for wd, co in psi) == set(base)
    PHI = {0: {2: 1, 0: 5, -2: 1}, 1: {1: 1, -1: 1}, 2: {0: 1}}
    for wd, co in psi:
        van = van_of(wd)
        dist = len(van - X5)
        nL = wd.count("L")
        pred = {}
        for k, val in PHI[dist].items():
            e2 = 12 - (k - (nL - 5))
            assert e2 % 2 == 0
            pred[e2 // 2] = pred.get(e2 // 2, 0) - (-1) ** dist * val
        assert pred == co, (wd, co, pred)

    # ------------------------------------------------------------ the box map (wall_factorization_2.tex)
    # Lean cells (row, column), 0-indexed, of mu = (2,1), nu = (2,1), lambda = (3,2,1); partition 0 = mu,
    # 1 = nu, 2 = lambda. Lemma lem:stairembed at C = 2: V_0 = {(3,1)}, V_1 = {(2,2)}, V_2 = {(1,3)}
    # (1-indexed); c_00 = (3,1), c_10 = (2,1), c_11 = (2,2), c_20 = (1,1), c_21 = (1,2), c_22 = (1,3)
    # in lambda; a_10 = (2,1), a_20 = (1,1), a_21 = (1,2) in mu; p = (1,1), b_* = (1,2), b_0 = (2,1)
    # in nu. Definition def:hooklattice: lattice box (i, j) is b_0 for (0, 0), c_ij for i >= j, and
    # a_ji for i < j. Chamber_kpoly_c2_check.py, part (5): lattice box (i, j) has the coordinates A_ij
    # and B_ji, the pivot the coordinates a_p and b_p.
    LATTICE_CELL = {(0, 0): (1, (1, 0)),
                    (1, 0): (2, (1, 0)), (1, 1): (2, (1, 1)), (2, 0): (2, (0, 0)),
                    (2, 1): (2, (0, 1)), (2, 2): (2, (0, 2)),
                    (0, 1): (0, (1, 0)), (0, 2): (0, (0, 0)), (1, 2): (0, (0, 1))}
    PIVOT_CELL = (1, (0, 0))
    OBSERVERS = [(2, (2, 0)), (1, (0, 1))]                 # c_00 in lambda, b_* in nu
    PARTS = {0: [2, 1], 1: [2, 1], 2: [3, 2, 1]}

    def cells(part):
        return [(r, c) for r, ln in enumerate(PARTS[part]) for c in range(ln)]

    def arm_leg(part, cell):
        r, c = cell
        rows = PARTS[part]
        arm = rows[r] - c - 1
        leg = sum(1 for rr in range(len(rows)) if rr > r and rows[rr] > c)
        return arm, leg

    for part, cell in OBSERVERS:
        assert arm_leg(part, cell) == (0, 0)
    # the box of each frame coordinate: the pivot box has a_p, b_p; lattice box (i, j) has A_ij, B_ji
    box_cell = [None] * 10
    for b, u in enumerate(UPPER):
        n = NAME[u]
        nc = NAME[COMP[u]]
        if "ap" in (n[0], nc[0]):
            box_cell[b] = PIVOT_CELL
        else:
            a = n if n[0] == "A" else nc
            box_cell[b] = LATTICE_CELL[(a[1], a[2])]
    allc = sorted(box_cell + OBSERVERS)
    assert allc == sorted((p, c) for p in range(3) for c in cells(p)), "the box map is not a bijection"
    for b in range(10):
        a, l = arm_leg(*box_cell[b])
        assert a + l + 1 == kp["hook_lengths"][b]
        assert (a, l) == {1: (0, 0), 3: (1, 1), 5: (2, 2)}[a + l + 1]
    # the hook length of the data against the weights of the coordinates (LINE_WT of the proof worker)
    LINE_WT, OFF = [(3, 0), (2, 1), (1, 2), (2, 1), (1, 2), (0, 3)], (4, 4)
    for b, u in enumerate(UPPER):
        S = SUBS[u]
        x = sum(LINE_WT[i][0] for i in S) - OFF[0]
        y = sum(LINE_WT[i][1] for i in S) - OFF[1]
        assert x - y == kp["hook_lengths"][b]

    # the state of each of the twelve cells for the frame word w (letter U: the upper coordinate vanishes)
    def flipst(s):
        return "L" if s == "U" else "U"

    def frame_diag(w):
        st = {}
        for b in range(10):
            part, cell = box_cell[b]
            st[(part, cell)] = flipst(w[b]) if part == 2 else w[b]
        for oc in OBSERVERS:
            st[oc] = "U"
        return st

    def weight_of(st):
        nl = lambda part: sum(1 for c in cells(part) if st[(part, c)] == "L")
        return nl(0) + nl(1) - nl(2)

    # the 27-term sum (chamber_kpoly_c2_check.py, part (5); wall_factorization_2.tex, ex:C2)
    Aij = lambda i, j: IDX[tuple(sorted((set(range(3)) - {i}) | {3 + j}))]
    Bji = lambda j, i: COMP[Aij(i, j)]
    ap_, bp_ = IDX[(0, 1, 2)], IDX[(3, 4, 5)]

    def trans(Dset, pivot):
        return frozenset([Bji(j, i) if (i, j) in Dset else Aij(i, j) for i in range(3) for j in range(3)] + [pivot])

    def full_diag(S, A):
        """Definition def:fulldiagram: U at the lattice boxes of lambda and mu in S and at c_00, b_*;
        L at b_0 if (0,0) in S and U otherwise; A at the pivot; L at every other box."""
        st = {}
        for (i, j), (part, cell) in LATTICE_CELL.items():
            if (i, j) == (0, 0):
                st[(part, cell)] = "L" if (0, 0) in S else "U"
            else:
                st[(part, cell)] = "U" if (i, j) in S else "L"
        st[PIVOT_CELL] = A
        for oc in OBSERVERS:
            st[oc] = "U"
        return st

    diag = [(i, i) for i in range(3)]
    off = [(i, j) for i in range(3) for j in range(3) if i != j]
    # coefficient codes: 0 = s^2 + 4 + s^(-2), 1 = -(s + s^(-1)), 2 = 1
    paper = []                     # (lattice set S, pivot state, code, (e, |rho|) or name)
    paper.append((frozenset(diag), "L", 0, (0, 0)))
    for k in range(3):
        paper.append((frozenset(x for x in diag if x != (k, k)), "L", 1, (0, 1)))
        paper.append((frozenset([(k, k)]), "L", 2, (0, 2)))
    for (i, j) in off:
        paper.append((frozenset(diag + [(i, j)]), "L", 1, (1, 0)))
        paper.append((frozenset([(i, i), (j, j), (i, j)]), "L", 2, (1, 1)))
    for e1, e2 in itertools.combinations(off, 2):
        if not ({e1[0], e2[0]} & {e1[1], e2[1]}):
            paper.append((frozenset(diag + [e1, e2]), "L", 2, (2, 0)))
    paper.append((frozenset(), "U", 2, "P_U"))
    paper.append((frozenset(), "L", 1, "P_L"))
    assert len(paper) == 27
    assert [sum(1 for t in paper if t[2] == c) for c in range(3)] == [1, 10, 16]
    TABLE_WT = {(0, 0): [2], (0, 1): [1, 1, 1], (0, 2): [0, 0, 0], (1, 0): [1, 1, 1, 3, 3, 3],
                (1, 1): [0, 0, 0, 2, 2, 2], (2, 0): [0, 0, 2, 2, 4, 4], "P_U": [-2], "P_L": [-1]}
    got_wt = {}
    paper_words = []
    for S, A, code, row in paper:
        st = full_diag(S, A)
        tv = trans(S, bp_ if A == "L" else ap_)
        wd = word_of(tv)
        assert frame_diag(wd) == st, "def:fulldiagram and the frame word give different diagrams"
        u = sum(1 for (i, j) in S if i < j)
        ell = sum(1 for (i, j) in S if i > j)
        m = sum(1 for (i, j) in S if i == j)
        assert weight_of(st) == m + ell - u - 1 - (1 if A == "U" else 0)          # lem:fullweights
        assert weight_of(st) == sum(1 for k in tv if not IS_UPPER[k]) - 5
        got_wt.setdefault(row, []).append(weight_of(st))
        paper_words.append(wd)
    assert {k: sorted(v) for k, v in got_wt.items()} == TABLE_WT
    assert len(set(paper_words)) == 27
    val1 = {0: 6, 1: -2, 2: 1}
    assert sum(val1[t[2]] for t in paper) == 2
    assert sum(val1[t[2]] * weight_of(full_diag(t[0], t[1])) for t in paper) == 0

    # the twelve chambers: weights, and 26 different diagrams each
    for wd, edges, isrep in chambers:
        words = [wd] + ["".join(flipst(wd[x]) if x == b else wd[x] for x in range(10)) for b in range(10)] + \
                ["".join(flipst(wd[x]) if x in e else wd[x] for x in range(10)) for e in edges]
        assert len(set(words)) == 26
        assert all(weight_of(frame_diag(x)) == x.count("L") - 5 for x in words)

    # ------------------------------------------------------------ hidden_structure_sum.json
    m0 = hs["matches"][0]
    fr = m0["from_representative"]
    assert fr["orbit_id_in_chamber_fan_c2"] == 5
    sig = fr["sigma"]
    pm = perm_of_sigma(sig)
    if fr["then_complement"]:
        pm = tuple(COMP[x] for x in pm)
    img = {frozenset(pm[k] for k in van): m for van, m in base.items()}
    hs_sum = {frozenset(van): m for van, m in m0["sum"]}
    assert img == hs_sum and len(m0["sum"]) == 26
    assert sorted(sig) == list(range(6)) and not fr["then_complement"]
    assert sig == [0, 1, 2, 4, 3, 5]                       # the transposition of 3 and 4
    pboxes = [b["name"] for b in hs["paper_boxes"]]
    assert len(pboxes) == 10
    bij = m0["bijections"][0]
    pu = [bij[b]["u_coordinate"] for b in pboxes]
    assert all(SUBS[bij[b]["u_coordinate"]] == tuple(bij[b]["subset"]) for b in pboxes)
    assert sorted(pu) == sorted(UPPER)
    puv = [b["u_vanishes_in_X"] for b in hs["paper_boxes"]]
    theta = [(pboxes.index(a), pboxes.index(b)) for a, b in hs["theta"]]
    assert len(set(frozenset(e) for e in theta)) == 15

    def pvan(flipped):
        return frozenset(pu[b] if (puv[b] != (b in flipped)) else COMP[pu[b]] for b in range(10))

    psum = {pvan(()): 7}
    for b in range(10):
        psum[pvan((b,))] = 2
    for e in theta:
        psum[pvan(e)] = 1
    assert psum == hs_sum

    # ================================================================ write S6StanleySumsData.lean
    out = []
    w = out.append
    w("import StanleyConj.S6Wedge")
    w("")
    w("/-!")
    w("# The chambers of the Plücker frame at `C = 2`: data (generated file)")
    w("")
    w("This file lists the data of the chambers of the Plücker frame at `C = 2`: the Stanley expansions")
    w("of six representative chambers, the Gröbner basis of the limit of one of them, and the Stanley sum")
    w("of the paper \"Hidden structure\". It is generated by `tools/gen_c2_stanley_data.py` from")
    w("`checks/chamber_fan_c2.json` and `checks/hidden_structure_sum.json`. Do not edit by hand; change")
    w("the data or the script and run `python3 -I tools/gen_c2_stanley_data.py` from the repository root. The")
    w("provenance of the data (with SHA-256 sums) and the checks the script makes are in the docstring of")
    w("the script. The statements that use the data are in `S6StanleySums.lean` and")
    w("`S6HiddenStructure.lean`.")
    w("")
    w("**Sources.** The two data files are ours and unpublished. The Stanley sum is the sum with the label")
    w("`eq:721sum` of R. Mickler, *Hidden structure of Jack Littlewood–Richardson coefficients*")
    w("(`stanley/arxiv/final.tex`, submitted, version of 13 September 2026).")
    w("")
    w("The data file numbers the coordinates `0, …, 19` by the 3-subsets of `{0, …, 5}` in")
    w("lexicographic order. Here a coordinate is the element `m` of `YCoord 3` with `plSet m` equal to")
    w("that subset (`c2CoordList`, checked by `decide` in `S6StanleySums.lean`).")
    w("")
    w("* `c2CoordList`, `c2SubsetList`: the 20 coordinates and their 3-subsets, in the order of the")
    w("  data file. `c2UpperList`: the coordinate `u_b` of each of the ten boxes (key `upper`).")
    w("* `c2DList`: the six vectors `d_1, …, d_6` (key `d_vectors`), entry `k` at the coordinate")
    w("  `k` of the data file.")
    w("* `c2RepList`: for one chamber of each of the six orbits, in the order of the table of")
    w("  `stanley_sums_weyl_action_lean_brief.md`, Part 2 (no edge, one edge, path with two edges,")
    w("  triangle, star with three edges, star with four edges), its Stanley expansion (key `cycle`):")
    w("  each transversal is given by its ten")
    w("  vanishing coordinates, with its value. `c2RepTypeList`: the type `(i, ε, Γ)` of the same")
    w("  chambers, with the indices `1, …, 6` of the data file written `0, …, 5`.")
    w("* `c2Weight0List`: the weight `weight20` of the chamber without an edge, shifted by %d so" % shift)
    w("  that its entries are natural numbers.")
    w("* `c2Limit0Terms`: the 52 initial forms of the reduced Gröbner basis of that chamber (key")
    w("  `groebner_basis`, the terms marked as initial; these are the terms of lowest degree for")
    w("  `weight20`), as lists of terms `(c, [m₁, …, m_d])` meaning `c · p_{m₁} ⋯ p_{m_d}` in the")
    w("  Plücker coordinates `p_S`, `S = plSet m`. They are stated for `Yideal 3` after the substitution")
    w("  `p_S = eps m · z m` (`c2Limit0Gen` in `S6StanleySums.lean`).")
    w("* `hsSumList`: the Stanley sum of the chamber of `hidden_structure_sum.json`, match 0 (key")
    w("  `sum`): the sum (eq:721sum) of `stanley/arxiv/final.tex`, as a function on transversals.")
    w("  `hsPaperBoxNames`, `hsPaperBoxU`, `hsPaperUVanish`, `hsThetaList`: the paper's ten boxes, the")
    w("  coordinate `u_b` of the box of the frame that bijection 0 of match 0 assigns to each, whether")
    w("  `u_b` vanishes on the paper's diagram `X`, and the fifteen edges `Θ` of the paper's Petersen")
    w("  graph, as pairs of indices of boxes.")
    w("-/")
    w("")
    w("namespace UnionCorr")
    w("")
    w("namespace FrameSums.C2")
    w("")
    w("/-- **The 20 coordinates in the order of the data file**: entry `k` is the coordinate whose")
    w("3-subset `plSet` is the `k`-th 3-subset of `{0, …, 5}` in lexicographic order (generated). -/")
    w("def c2CoordList : List (YCoord 3) :=")
    w("  [%s]" % ", ".join(lean_coord(NAME[k]) for k in range(20)))
    w("")
    w("/-- The 3-subsets of `{0, …, 5}` in lexicographic order (key `subsets`, generated). -/")
    w("def c2SubsetList : List (Finset (Fin 6)) :=")
    w("  [%s]" % ", ".join(finset_term(S) for S in SUBS))
    w("")
    w("/-- **The coordinates `u_b` of the ten boxes** (key `upper`, generated), in the order of the")
    w("data file; box `b` is the pair `{u_b, complE u_b}`. -/")
    w("def c2UpperList : List (YCoord 3) :=")
    w("  [%s]" % ", ".join(lean_coord(NAME[u]) for u in UPPER))
    w("")
    w("/-- **The six vectors `d_1, …, d_6`** (key `d_vectors`, generated): entry `k` of list `i` is")
    w("the value of `d_{i+1}` at the coordinate `k` of the data file. -/")
    w("def c2DList : List (List ℤ) := [")
    for i, d in enumerate(DV):
        w("  [%s]%s" % (", ".join(str(x) for x in d), "," if i < 5 else ""))
    w("]")
    w("")
    w("/-- **The Stanley expansions of the six representative chambers** (key `cycle`, generated), in")
    w("the order of the table of `stanley_sums_weyl_action_lean_brief.md`, Part 2. Each entry is a")
    w("transversal, given by its ten vanishing")
    w("coordinates, with its value. -/")
    w("def c2RepList : List (List (List (YCoord 3) × ℤ)) := [")
    for jj, oid in enumerate(order):
        o = orbits[oid]
        w("  -- %d: %s (orbit id %d of the data file, stabilizer of order %d, value %d at X)"
          % (jj, TABLE[jj][0], oid, o["stab"], 7 - len(info[oid][2])))
        rows = []
        for van, m in o["cycle"]:
            rows.append("([%s], %d)" % (", ".join(lean_coord(NAME[k]) for k in van), m))
        w("  [%s]%s" % (",\n   ".join(rows), "," if jj < 5 else ""))
    w("]")
    w("")
    w("/-- **The types `(i, ε, Γ)` of the six representative chambers** (key `type`, generated): the")
    w("index `i` of the largest `|x_i|`, `ε = (x_i > 0)`, and the edges of `Γ`. -/")
    w("def c2RepTypeList : List (Fin 6 × Bool × List (Fin 6 × Fin 6)) := [")
    for jj, oid in enumerate(order):
        i, sg, gam = info[oid][:3]
        w("  (%d, %s, [%s])%s" % (i, "true" if sg > 0 else "false",
                                  ", ".join("(%d, %d)" % e for e in gam), "," if jj < 5 else ""))
    w("]")
    w("")
    w("/-- **A weight in the chamber without an edge**: `weight20` of orbit 5 of the data file plus")
    w("%d, entry `k` at the coordinate `k` of the data file (generated). Its two coordinates of every" % shift)
    w("box sum to %d. -/" % kappa0)
    w("def c2Weight0List : List ℕ :=")
    w("  [%s]" % ", ".join(str(x) for x in w0))
    w("")
    w("/-- **The 52 generators of the limit of the chamber without an edge, in the Plücker")
    w("coordinates** (key `groebner_basis` of orbit 5, the terms marked as initial, generated): the")
    w("term `(c, [m₁, …, m_d])` is `c · p_{m₁} ⋯ p_{m_d}`, with `p_S` the Plücker coordinate of the")
    w("3-subset `S = plSet m`. -/")
    w("def c2Limit0Terms : List (List (ℤ × List (YCoord 3))) := [")
    for gi, form in enumerate(init_forms):
        terms = ", ".join("(%d, [%s])" % (co, ", ".join(lean_coord(NAME[k]) for k in vs)) for co, vs in form)
        w("  [%s]%s" % (terms, "," if gi < len(init_forms) - 1 else ""))
    w("]")
    w("")
    w("/-- **The Stanley sum of the paper \"Hidden structure\"** (`hidden_structure_sum.json`, match 0,")
    w("key `sum`, generated): the sum (eq:721sum) of `stanley/arxiv/final.tex` as a function on the")
    w("transversals of the frame, each given by its ten vanishing coordinates, with the values")
    w("`7, 2, 1` (the paper's signs `(-1)^d` are not included). -/")
    w("def hsSumList : List (List (YCoord 3) × ℤ) :=")
    rows = ["([%s], %d)" % (", ".join(lean_coord(NAME[k]) for k in van), m) for van, m in m0["sum"]]
    w("  [%s]" % ",\n   ".join(rows))
    w("")
    w("/-- The names of the paper's ten boxes (`hidden_structure_sum.json`, key `paper_boxes`; the box")
    w("`b3~` stands for the boxes `b3`, `c1`, `c6` of the paper, key `virtual_box`). -/")
    w("def hsPaperBoxNames : List String :=")
    w("  [%s]" % ", ".join('"%s"' % b for b in pboxes))
    w("")
    w("/-- The coordinate `u_b` of the box of the frame assigned to each paper box by bijection 0 of")
    w("match 0 (generated). -/")
    w("def hsPaperBoxU : List (YCoord 3) :=")
    w("  [%s]" % ", ".join(lean_coord(NAME[u]) for u in pu))
    w("")
    w("/-- Whether the coordinate `u_b` of each paper box vanishes on the paper's diagram `X`")
    w("(key `u_vanishes_in_X`, generated). -/")
    w("def hsPaperUVanish : List Bool :=")
    w("  [%s]" % ", ".join("true" if x else "false" for x in puv))
    w("")
    w("/-- The fifteen edges of the paper's Petersen graph `Θ` (key `theta`), as pairs of indices into")
    w("`hsPaperBoxNames` (generated). -/")
    w("def hsThetaList : List (ℕ × ℕ) :=")
    w("  [%s]" % ", ".join("(%d, %d)" % e for e in theta))
    w("")
    w("end FrameSums.C2")
    w("")
    w("end UnionCorr")
    w("")
    with open(OUT_SUMS, "w") as fh:
        fh.write("\n".join(out))
    print("wrote %s (%d lines)" % (OUT_SUMS, len(out)))

    # ================================================================ write S6MacStanleySumsData.lean
    def hs_word(wd):
        return "[" + ", ".join("." + ch for ch in wd) + "]"

    out = []
    w = out.append
    w("import StanleyConj.StanleyDiagram")
    w("")
    w("/-!")
    w("# Macdonald Stanley sums at `C = 2`: data (generated file)")
    w("")
    w("This file lists the data of the Macdonald Stanley sums at `C = 2`: the cells of the ten boxes of the")
    w("frame, the 27 terms of the sum of `wall_factorization_2.tex`, the twelve chambers without an edge,")
    w("and the Macdonald expansion of one limit. It is generated by `tools/gen_c2_stanley_data.py` from")
    w("`checks/chamber_fan_c2.json` and `checks/chamber_kpoly_c2.json`. Do not edit by hand; change the")
    w("data or the script and run `python3 -I tools/gen_c2_stanley_data.py` from the repository root. The")
    w("provenance of the data and the checks the script makes are in the docstring of the script. The")
    w("statements that use the data are in `S6MacStanleySums.lean`.")
    w("")
    w("**Sources.** The two data files are ours and unpublished. `wall_factorization_2.tex`")
    w("(`stanley/hidden_structure_2/`, line numbers of the version of 9 December 2026), cited below, is")
    w("ours and unpublished.")
    w("")
    w("The ten boxes of the frame are numbered `0, …, 9` in the order of key `upper` of")
    w("`chamber_fan_c2.json`. A *frame word* is a list of ten states, one for each box: `U` when the")
    w("coordinate `u_b` vanishes on the transversal (the upper hook `1 - T_b`), `L` when `complE u_b`")
    w("vanishes (the lower hook `1 - T_b / c`).")
    w("")
    w("* `c2BoxCellList`: the cell of the triple `((2,1), (2,1); (3,2,1))` of each box, as")
    w("  `(k, (row, column))` with `k = 0` for `μ`, `1` for `ν`, `2` for `λ` (cells 0-indexed). It is")
    w("  the box map of `wall_factorization_2.tex`, Lemma `lem:stairembed` (l. 1066) and Definition")
    w("  `def:hooklattice` (l. 1165), at `C = 2`: box 0 is the pivot `p`, the boxes of the lattice")
    w("  boxes `(i, j)` with `i ≥ j` other than `(0, 0)` are the cells `c_ij` of `λ`, those with")
    w("  `i < j` the cells `a_ji` of `μ`, and the box of `(0, 0)` is the cell `b_0` of `ν`. The")
    w("  observers `c_00 = (2, 0)` of `λ` and `b_* = (0, 1)` of `ν` are the two cells that are no box")
    w("  (`c2ObserverList`). The script checks the hook lengths of the cells against key")
    w("  `hook_lengths` of `chamber_kpoly_c2.json`.")
    w("* `c2LatticeCellList`: the cell of each lattice box `(i, j)` (Definition `def:hooklattice`), and")
    w("  `c2PivotCell`.")
    w("* `c2PaperTermList`: the 27 terms of Example `ex:C2` (l. 5786): the 25 admissible lattice")
    w("  diagrams (as the sets `S` of their lattice boxes) with the pivot state `L`, and `P_U`, `P_L`")
    w("  (the empty set with the pivot state `U`, `L`), each with the code of its coefficient:")
    w("  `0` for `s² + 4 + s⁻²`, `1` for `-(s + s⁻¹)`, `2` for `1`.")
    w("* `c2ChamberX0List`, `c2ChamberEdgeList`: for each of the twelve chambers without an edge (the")
    w("  orbit of orbit 5 of `chamber_fan_c2.json` under the geometric Weyl group; the representative")
    w("  first), the frame word of its attracting diagram `X` (value 7) and the fifteen pairs of boxes")
    w("  whose double flip of `X` has the value 1 (the edges of a Petersen graph on the ten boxes).")
    w("* `c2Psi0List`, `c2ShiftBoxList`: key `expansion` of orbit 5 of `chamber_kpoly_c2.json` (26")
    w("  terms: a frame word and a Laurent polynomial in `c`, as pairs `(exponent, coefficient)`), and")
    w("  key `shift_boxes` (the boxes with `L` in `X`). Key `power_of_c_taken_out` is `0`.")
    w("-/")
    w("")
    w("namespace MacStanleySums")
    w("")
    w("namespace C2")
    w("")
    w("/-- **The cells of the ten boxes of the frame** (`wall_factorization_2.tex`, Lemma")
    w("`lem:stairembed` and Definition `def:hooklattice`, at `C = 2`): entry `b` is `(k, c)`, the cell `c`")
    w("of `μ` (`k = 0`), `ν` (`k = 1`) or `λ` (`k = 2`) (generated). -/")
    w("def c2BoxCellList : List (Fin 3 × (ℕ × ℕ)) :=")
    w("  [%s]" % ", ".join("(%d, (%d, %d))" % (p, c[0], c[1]) for p, c in box_cell))
    w("")
    w("/-- **The two observers**: `c_00 = (2, 0)` of `λ` and `b_* = (0, 1)` of `ν`, both with arm and")
    w("leg `0` (Lemma `lem:stairembed`). -/")
    w("def c2ObserverList : List (Fin 3 × (ℕ × ℕ)) :=")
    w("  [%s]" % ", ".join("(%d, (%d, %d))" % (p, c[0], c[1]) for p, c in OBSERVERS))
    w("")
    w("/-- **The cells of the lattice boxes** (Definition `def:hooklattice`): `(0, 0)` is `b_0`,")
    w("`(i, j)` with `i ≥ j` is `c_ij`, `(i, j)` with `i < j` is `a_ji` (generated). -/")
    w("def c2LatticeCellList : List ((ℕ × ℕ) × (Fin 3 × (ℕ × ℕ))) :=")
    w("  [%s]" % ", ".join("((%d, %d), (%d, (%d, %d)))" % (i, j, p, c[0], c[1])
                           for (i, j), (p, c) in sorted(LATTICE_CELL.items())))
    w("")
    w("/-- The cell of the pivot `p`, the first box of the row of length two of `ν`. -/")
    w("def c2PivotCell : Fin 3 × (ℕ × ℕ) := (%d, (%d, %d))" % (PIVOT_CELL[0], PIVOT_CELL[1][0], PIVOT_CELL[1][1]))
    w("")
    w("/-- **The 27 terms of Example `ex:C2`** (generated): the set `S` of lattice boxes, the state")
    w("of the pivot, and the code of the coefficient (`0`: `s² + 4 + s⁻²`, `1`: `-(s + s⁻¹)`, `2`: `1`).")
    w("The comment gives the row `(e, |ρ|)` of the table of the example, or `P_U`, `P_L`. -/")
    w("def c2PaperTermList : List (List (ℕ × ℕ) × HookState × ℕ) := [")
    for ti, (S, A, code, row) in enumerate(paper):
        rowtxt = row if isinstance(row, str) else "(e, |ρ|) = (%d, %d)" % row
        w("  -- %s" % rowtxt)
        w("  ([%s], .%s, %d)%s" % (", ".join("(%d, %d)" % b for b in sorted(S)), A, code,
                                   "," if ti < len(paper) - 1 else ""))
    w("]")
    w("")
    w("/-- **The frame words of the attracting diagrams of the twelve chambers without an edge**")
    w("(generated; the representative chamber, orbit 5 of `chamber_fan_c2.json`, first). -/")
    w("def c2ChamberX0List : List (List HookState) := [")
    for ci, (wd, edges, isrep) in enumerate(chambers):
        w("  %s%s" % (hs_word(wd), "," if ci < len(chambers) - 1 else ""))
    w("]")
    w("")
    w("/-- **The fifteen edges of each of the twelve chambers** (generated): the pairs of boxes whose")
    w("double flip of the attracting diagram has the value 1 in the Stanley sum of the chamber. -/")
    w("def c2ChamberEdgeList : List (List (ℕ × ℕ)) := [")
    for ci, (wd, edges, isrep) in enumerate(chambers):
        w("  [%s]%s" % (", ".join("(%d, %d)" % e for e in edges), "," if ci < len(chambers) - 1 else ""))
    w("]")
    w("")
    w("/-- **The Macdonald expansion of the limit of the chamber without an edge** (key `expansion` of")
    w("orbit 5 of `chamber_kpoly_c2.json`, generated): a frame word and the coefficient `ψ`, a Laurent")
    w("polynomial in `c` given by the pairs `(exponent, coefficient)`. -/")
    w("def c2Psi0List : List (List HookState × List (ℤ × ℤ)) := [")
    for pi_, (wd, co) in enumerate(psi):
        w("  (%s, [%s])%s" % (hs_word(wd), ", ".join("(%d, %d)" % (e, v) for e, v in sorted(co.items())),
                              "," if pi_ < len(psi) - 1 else ""))
    w("]")
    w("")
    w("/-- The boxes whose coordinate `complE u_b` vanishes on the attracting diagram of the")
    w("representative chamber (key `shift_boxes`, generated). -/")
    w("def c2ShiftBoxList : List ℕ := [%s]" % ", ".join(str(b) for b in k5["shift_boxes"]))
    w("")
    w("end C2")
    w("")
    w("end MacStanleySums")
    w("")
    with open(OUT_MAC, "w") as fh:
        fh.write("\n".join(out))
    print("wrote %s (%d lines)" % (OUT_MAC, len(out)))
    print("checks passed: coordinates, upper, d-vectors, six orbits (types, transversals, values, orbit sizes), "
          "52 initial forms (lowest weight20-degree, homogeneous for the total degree, GL_6 and frameWt), "
          "transport p_S = eps m z m at %d points of Yset 3, twelve chambers (Petersen graphs), "
          "chamber_kpoly orbit 5 (26 terms, coefficient formula), box map (hook lengths), "
          "27-term sum (def:fulldiagram = frame word, weights of lem:fullweights and ex:C2, counts 1, 10, 16), "
          "hidden_structure_sum match 0 (image of orbit 5, paper sum through bijection 0)" % npts)
    return 0


if __name__ == "__main__":
    sys.exit(main())
