"""Exact checks of Stanley cycles in three framed cone models, over QQ.

Run with `sage -python -B checks/stanley_chambers.py {c2,hook4,case2}`.
Give the number of generic random weights as the next argument (default 3 for hook4,
30 for CASE2). With `--walk PATH`, the count instead limits the prefix of the CASE2
walk checked (default: the entire walk). `--kpoly` also checks exact exponent support
for C=2 and CASE2. Use a small count for CASE2 to limit computation time.
These checks do not enumerate the chamber fan or identify the CASE2 model with a
tangent cone of the union correspondence.

The models and conventions follow positivity_chamber_fan_c2.py,
positivity_zeta_symmetry_tangent_cone.py and positivity_chamber_shape_random_case2.py
(Mickler, hidden_structure_2/code). This checks multiplicities directly, not by
evaluating the frame multidegree at finitely many specializations.
"""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
import json
from math import factorial, prod
from pathlib import Path
from random import Random

from sage.all import QQ, ZZ, Polyhedron, PolynomialRing, TermOrder, identity_matrix, matrix


def c2_model():
    subsets = list(combinations(range(6), 3))
    r = PolynomialRing(QQ, ["p" + "".join(map(str, s)) for s in subsets])
    p = dict(zip(subsets, r.gens()))

    def plucker(s):
        if len(set(s)) < 3:
            return r.zero()
        inversions = sum(a > b for a, b in combinations(s, 2))
        return (-1) ** inversions * p[tuple(sorted(s))]

    rels = [
        sum((-1) ** j * plucker(a + (b[j],)) * plucker(b[:j] + b[j + 1 :])
            for j in range(4))
        for a in combinations(range(6), 2) for b in combinations(range(6), 4)
    ]
    return r.ideal([f for f in rels if f]), pairs_from_subsets(subsets)


def pairs_from_subsets(subsets):
    label = {frozenset(s): i for i, s in enumerate(subsets)}
    full = frozenset(range(6))
    return [(i, j) for s, i in label.items() if i < (j := label[full - s])]


def hook4_model():
    n = 4
    a = [f"a{i}{j}" for i in range(n) for j in range(n)]
    b = [f"b{j}{i}" for i in range(n) for j in range(n)]
    names = ["ap"] + a + b + ["bp"]
    r = PolynomialRing(QQ, names)
    g = r.gens_dict()
    A = matrix(r, n, n, lambda i, j: g[f"a{i}{j}"])
    B = matrix(r, n, n, lambda j, i: g[f"b{j}{i}"])
    ap, bp = g["ap"], g["bp"]
    scalar = ap * bp * identity_matrix(r, n)
    minors = [A.matrix_from_rows_and_columns(u, v).det()
              for u in combinations(range(n), 2) for v in combinations(range(n), 2)]
    model = r.ideal((bp * A).list() + (A * B + scalar).list()
                    + (B * A + scalar).list() + minors)

    # Check the model: containment in the tangent ideal
    # via lowest forms, followed by equality of Hilbert series for a positive grading.
    e = PolynomialRing(QQ, ["s"] + names)
    ae, be, pe, qe = A.change_ring(e), B.change_ring(e), e("ap"), e("bp")
    s = e.gen(0)
    graph = e.ideal([s * qe - 1, pe + s ** 2 * be.det()]
                    + (ae - s * be.adjugate()).list()).elimination_ideal([s])
    lifts = (qe * ae - be.adjugate()).list()
    for u in combinations(range(n), 2):
        for v in combinations(range(n), 2):
            vbar = [i for i in range(n) if i not in v]
            ubar = [i for i in range(n) if i not in u]
            lifts.append(ae.matrix_from_rows_and_columns(u, v).det()
                         + (-1) ** (sum(u) + sum(v)) * pe
                         * be.matrix_from_rows_and_columns(vbar, ubar).det())
    diag = pe * qe * identity_matrix(e, n)
    lifts += (ae * be + diag).list() + (be * ae + diag).list()
    assert all(f in graph for f in lifts)
    wt = [2] * (n * n + 1) + [1] * (n * n + 1)
    rw = PolynomialRing(QQ, names, order=TermOrder("wdegrevlex", wt))
    y = rw.ideal([rw(str(f)) for f in graph.gens()])
    jw = rw.ideal([rw(f) for f in model.gens()])
    assert jw.hilbert_series(grading=wt) == y.hilbert_series(grading=wt)
    return model, [(0, 33)] + [(i, i + 16) for i in range(1, 17)]


def case2_model():
    names = [f"{m}{i}{j}" for m in ("M", "N") for i in range(4) for j in range(4)]
    r = PolynomialRing(QQ, names)
    g = r.gens_dict()
    M, N = (matrix(r, 4, 4, lambda i, j: g[f"{m}{i}{j}"]) for m in ("M", "N"))
    mn = M * N
    diag = mn[0, 0] * identity_matrix(r, 4)
    rels = (mn - diag).list() + (N * M - diag).list()
    for u in combinations(range(4), 2):
        for v in combinations(range(4), 2):
            vc = [i for i in range(4) if i not in v]
            uc = [i for i in range(4) if i not in u]
            rels.append(N.matrix_from_rows_and_columns(u, v).det()
                        - (-1) ** (sum(u) + sum(v)) * M.matrix_from_rows_and_columns(vc, uc).det())
    return r.ideal([f for f in rels if f]), [(4 * i + j, 16 + 4 * j + i)
                                            for i in range(4) for j in range(4)]


def initial_forms(ideal, weight, hilbert, *, return_leads=False, return_basis=False):
    """Weight initials via a verified refining order, retaining all minimum-weight terms."""
    r = ideal.ring()
    order_weight = [max(weight) + 1 - w for w in weight]
    rw = PolynomialRing(QQ, r.variable_names(), order=TermOrder("wdeglex", order_weight))
    lead, init, basis = [], [], []
    for f in rw.ideal([rw(g) for g in ideal.gens()]).groebner_basis():
        exponents = [tuple(a) for a in f.exponents()]
        assert len({sum(a) for a in exponents}) == 1
        scores = {a: sum(x * y for x, y in zip(a, order_weight)) for a in exponents}
        score = max(scores.values())
        top = {a: f[a] for a in scores if scores[a] == score}
        assert tuple(f.lm().exponents()[0]) == max(top)
        lead.append(r.monomial(*max(top)))
        init.append(r(top))
        if return_basis:
            basis.append((tuple(top), tuple(a for a in exponents if a not in top)))
    assert r.ideal(lead).hilbert_series() == hilbert
    if return_basis:
        return init, lead, basis
    return (init, lead) if return_leads else init


def frame_numerator(leads, pairs):
    """Integral Laurent coefficients after substituting the frame characters."""
    n = 2 * len(pairs)
    ring = PolynomialRing(ZZ, [f"y{i}" for i in range(n)])
    y = ring.gens()

    @cache
    def numerator(gens):
        if not gens:
            return ring.one()
        if not any(gens[0]):
            return ring.zero()
        j = max(range(n), key=lambda i: sum(bool(m[i]) for m in gens))
        if sum(bool(m[j]) for m in gens) <= 1:
            return prod(1 - ring.monomial(*m) for m in gens)
        # The exact sequence for multiplication by y_j gives the deletion/colon identity.
        deletion = tuple(m for m in gens if not m[j]) + (tuple(int(i == j) for i in range(n)),)
        colon = tuple(m[:j] + (m[j] - 1,) + m[j + 1:] if m[j] else m for m in gens)
        return numerator(minimize(deletion)) + y[j] * numerator(minimize(colon))

    def minimize(gens):
        minimal = []
        for m in sorted(set(gens), key=lambda e: (sum(e), e)):
            if not any(all(x <= z for x, z in zip(v, m)) for v in minimal):
                minimal.append(m)
        return tuple(minimal)

    fine = numerator(minimize(tuple(f.exponents()[0]) for f in leads))
    numerator.cache_clear()
    coefficients = defaultdict(int)
    for e, a in fine.dict().items():
        g = tuple(e[i] - e[j] for i, j in pairs) + (sum(e[j] for _, j in pairs),)
        coefficients[g] += a
    return {g: a for g, a in coefficients.items() if a}


def frame_exponents(leads, pairs):
    """Exact exponent sets after substituting the frame characters in the fine numerator."""
    coefficients = frame_numerator(leads, pairs)
    return [{g[i] for g in coefficients} for i in range(len(pairs))]


def cycle(initial, pairs, degree):
    # Weights in the frame torus: one difference per pair and the common pair-sum.
    def frame_degree(e):
        return tuple(e[a] - e[b] for a, b in pairs) + (sum(e[b] for _, b in pairs),)

    if any(len({frame_degree(e) for e in f.exponents()}) != 1 for f in initial):
        return None
    supports = {sum(1 << j for j, a in enumerate(e) if a)
                for f in initial for e in f.exponents()}
    minimal = []
    for s in sorted(supports, key=lambda x: (x.bit_count(), x)):
        if all(s & t != t for t in minimal):
            minimal.append(s)

    def planes(i, van, free):
        if any(free & s == s for s in minimal):
            return
        if i == len(pairs):
            yield van
            return
        a, b = pairs[i]
        yield from planes(i + 1, van + (a,), free | (1 << b))
        yield from planes(i + 1, van + (b,), free | (1 << a))

    transverse = PolynomialRing(QQ, [f"x{i}" for i in range(len(pairs))])
    result = {}
    for van in planes(0, (), 0):
        # The frame torus acts transitively on the nonzero free coordinates.
        # Its subgroup fixing those coordinates scales all transverse variables.
        # Thus the zero-dimensional fiber at all free coordinates = 1 computes
        # the length at the generic point of this coordinate plane.
        assignment = dict(zip(van, transverse.gens()))
        image = [assignment.get(i, transverse.one()) for i in range(2 * len(pairs))]
        fiber = transverse.ideal([f(*image) for f in initial])
        assert fiber.dimension() == 0
        result[tuple(sorted(van))] = int(fiber.vector_space_dimension())
    assert result and sum(result.values()) == degree
    return result


def report(label, weight, result):
    top = max(result.values())
    maxima = sorted(a for a, m in result.items() if m == top)
    print(f"{label}: {len(result)} diagrams, degree {sum(result.values())}, "
          f"maximum {top} at {maxima}", flush=True)
    print(f"  weight = {weight}", flush=True)


def check_c2_direct(ideal, pairs, degree, hilbert, data):
    """Recompute the one-edge cycle in the coordinates of the direct sum."""
    representative = next(orbit for orbit in data["orbits"] if orbit["id"] == 3)
    subsets = list(map(tuple, data["subsets"]))
    indices = {s: i for i, s in enumerate(subsets)}
    sigma = (0, 4, 1, 3, 2, 5)
    image = [indices[tuple(sorted(sigma[i] for i in s))] for s in subsets]
    weight = [0] * len(image)
    minimum = min(representative["weight20"])
    for i, j in enumerate(image):
        weight[j] = representative["weight20"][i] - minimum
    assert len({weight[i] + weight[j] for i, j in pairs}) == 1
    expected = {tuple(sorted(image[i] for i in a)): m for a, m in representative["cycle"]}
    result = cycle(initial_forms(ideal, weight, hilbert), pairs, degree)
    assert result == expected and sorted(result.values()) == [1] * 16 + [2] * 10 + [6]
    report("C=2 direct 27-term sum", weight, result)


def check_c2_petersen_wall(ideal, pairs, degree, hilbert, data, frame_pairs):
    """Check the common facet, iterated initials, both cycles and the wall restriction."""
    # These are the same three nonnegative vectors as in S6StanleyChamberWall.lean.
    wall = [1, 5, 4, 2, 1, 6, 4, 1, 5, 1, 5, 1, 5, 2, 0, 5, 4, 2, 1, 5]
    left = [1, 1, 2, 0, 1, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 2, 0, 1, 1]
    right = [2 - w for w in left]
    assert all(len({w[a] + w[b] for a, b in pairs}) == 1 for w in (wall, left, right))
    wall_ideal = ideal.ring().ideal(initial_forms(ideal, wall, hilbert))
    ring = ideal.ring()

    def degree_of(exp):
        return tuple(exp[a] - exp[b] for a, b in frame_pairs) + (sum(exp[b] for _, b in frame_pairs),)

    chi = tuple({2: 1, 3: -1, 5: -1, 13: -1}.get(a, 0) for a, _ in frame_pairs) + (1,)
    i = next(i for i, (a, _) in enumerate(frame_pairs) if a == 2)
    assert chi[i] == 1

    def restrict(g):
        return tuple(k - g[i] * ell for k, ell in zip(g, chi))

    assert all(len({restrict(degree_of(e)) for e in f.exponents()}) == 1 for f in wall_ideal.gens())
    facet, fine = [], []
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    normal = chi[:-1]
    wall_point = [wall[a] - 3 for a, _ in frame_pairs]
    assert dot(normal, wall_point) == 0
    for orbit_id, direction, sign in ((5, left, 1), (3, right, -1)):
        weight = [u + v for u, v in zip(wall, direction)]
        init, leads, basis = initial_forms(ideal, weight, hilbert, return_basis=True)
        assert ring.ideal(init) == ring.ideal(initial_forms(wall_ideal, direction, hilbert))
        expected = next(o for o in data["orbits"] if o["id"] == orbit_id)
        assert cycle(init, pairs, degree) == {tuple(sorted(a)): m for a, m in expected["cycle"]}
        assert ring.ideal(init) == ring.ideal(initial_forms(ideal, expected["weight20"], hilbert))
        # Inequalities from a reduced basis refining the weight. In these coordinates
        # the lower coordinate in each pair has the negative of the upper weight.
        inequalities = set()
        for minima, others in basis:
            base = degree_of(minima[0])[:-1]
            assert all(degree_of(a)[:-1] == base for a in minima)
            for m in others:
                inequalities.add(tuple(a - b for a, b in zip(degree_of(m)[:-1], base)))
        normal_here = tuple(sign * a for a in normal)
        assert dot(normal_here, [direction[a] - 1 for a, _ in frame_pairs]) > 0
        assert all(dot(h, wall_point) > 0 or
                   (dot(h, wall_point) == 0 and
                    any(h == tuple(c * n for n in normal_here) for c in {abs(a) for a in h} - {0}))
                   for h in inequalities)
        cone = Polyhedron(ieqs=[[0, *h] for h in inequalities], base_ring=QQ)
        face = Polyhedron(ieqs=[[0, *h] for h in inequalities], eqns=[[0, *normal]], base_ring=QQ)
        assert cone.dim() == 10 and face.dim() == 9
        facet.append(face)
        fine.append(frame_numerator(leads, frame_pairs))

    def specialize(numerator):
        result = defaultdict(int)
        for g, a in numerator.items():
            result[restrict(g)] += a
        return {g: a for g, a in result.items() if a}

    assert facet[0] == facet[1]
    assert fine[0] != fine[1] and specialize(fine[0]) == specialize(fine[1])
    print("C=2 Petersen wall: common facet, both iterated initials and cycles, "
          "distinct fine K-polynomials with equal wall restrictions", flush=True)


def hook_stabilizers(result):
    """Stabilizers of the multiplicity function and of its set of maxima."""
    top = max(result.values())
    maxima = {a for a, m in result.items() if m == top}
    sum_stab = max_stab = 0
    for row in permutations(range(4)):
        for col in permutations(range(4)):
            for trans in (False, True):
                grid = [4 * row[j] + col[i] if trans else 4 * row[i] + col[j]
                        for i in range(4) for j in range(4)]
                perm = [0] + [k + 1 for k in grid] + [k + 17 for k in grid] + [33]

                def image(a):
                    return tuple(sorted(perm[k] for k in a))

                max_stab += {image(a) for a in maxima} == maxima
                sum_stab += all(result.get(image(a)) == m for a, m in result.items())
    return sum_stab, max_stab


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=["c2", "hook4", "case2"])
    parser.add_argument("count", type=int, nargs="?")
    parser.add_argument("--walk", type=Path, help="CASE2 walk JSON with weights and cycles")
    parser.add_argument("--kpoly", action="store_true",
                        help="also recompute the exact frame exponents (slow for CASE2)")
    args = parser.parse_args()
    if args.walk and args.model != "case2":
        parser.error("--walk is only available for CASE2")
    if args.kpoly and args.model == "hook4":
        parser.error("--kpoly is available for C=2 and CASE2")
    ideal, pairs = {"c2": c2_model, "hook4": hook4_model, "case2": case2_model}[args.model]()
    hilbert = ideal.hilbert_series()
    assert ideal.dimension() == len(pairs)
    degree = ideal.hilbert_polynomial().leading_coefficient() * factorial(len(pairs) - 1)
    if args.model == "c2":
        data = json.loads(Path(__file__).with_name("chamber_fan_c2.json").read_text())
        subsets = list(map(frozenset, data["subsets"]))
        indices = {s: i for i, s in enumerate(subsets)}
        all_indices = frozenset(range(6))
        group = [
            [indices[all_indices - image if dual else image] for s in subsets
             for image in [frozenset(p[i] for i in s)]]
            for p in permutations(range(6)) for dual in (False, True)
        ]
        assert len({tuple(p) for p in group}) == 1440
        seen = set()
        kdata = {o["orbit"]: o.get("boxes_with_three_exponents", [])
                 for o in json.loads(Path(__file__).with_name("chamber_kpoly_c2.json").read_text())["orbits"]}
        order = [(indices[frozenset(s)], indices[all_indices - frozenset(s)]) for s in data["upper"]]
        for orbit in data["orbits"]:
            w = orbit["weight20"]
            initial, leads = initial_forms(ideal, w, hilbert, return_leads=True)
            result = cycle(initial, pairs, degree)
            assert result == {tuple(sorted(a)): m for a, m in orbit["cycle"]}
            report(f"C=2 orbit {orbit['id']}", w, result)
            if args.kpoly:
                exps = frame_exponents(leads, order)
                assert [i for i, xs in enumerate(exps) if len(xs) >= 3] == kdata[orbit["id"]]
                assert [i for i, xs in enumerate(exps) if max(xs) - min(xs) > 1] == kdata[orbit["id"]]
                print(f"  exact frame support: {len(kdata[orbit['id']])} obstructed boxes", flush=True)
            images = {frozenset((tuple(sorted(p[i] for i in a)), m) for a, m in result.items())
                      for p in group}
            assert len(images) * orbit["stab"] == len(group) and not (seen & images)
            seen.update(images)
        print(f"C=2: computed {len(seen)} distinct sums from the six checked representatives")
        check_c2_direct(ideal, pairs, degree, hilbert, data)
        check_c2_petersen_wall(ideal, pairs, degree, hilbert, data, order)
        return
    if args.walk:
        data = json.loads(args.walk.read_text())
        assert tuple(data["names"]) == ideal.ring().variable_names()
        for orbit in data["orbits"][:args.count]:
            initial, leads = initial_forms(ideal, orbit["weightN"], hilbert, return_leads=True)
            result = cycle(initial, pairs, degree)
            assert result == {tuple(sorted(a)): m for a, m in orbit["cycle"]}
            if args.kpoly:
                exps = frame_exponents(leads, pairs)
                wide = sum(max(xs) - min(xs) > 1 for xs in exps)
                assert 6 <= wide <= 13
                print(f"CASE2 orbit {orbit['id']}: exact frame support, {wide} obstructed boxes", flush=True)
        print(f"CASE2: checked {len(data['orbits'][:args.count])} stored cycles (not a completeness check)")
        return
    rng = Random(4242)
    count = args.count if args.count is not None else (30 if args.model == "case2" else 3)
    done = 0
    while done < count:
        values = [rng.randrange(-1000, 1000) for _ in range(2 * len(pairs))]
        pair_sum = rng.randrange(-1000, 1000)
        weight = [0] * len(values)
        for a, b in pairs:
            weight[a], weight[b] = values[a], pair_sum - values[a]
        initial, leads = initial_forms(ideal, weight, hilbert, return_leads=True)
        result = cycle(initial, pairs, degree)
        if result is not None:
            done += 1
            report(f"{args.model} generic weight {done}", weight, result)
            if args.kpoly:
                exps = frame_exponents(leads, pairs)
                wide = sum(max(xs) - min(xs) > 1 for xs in exps)
                print(f"  exact frame support: {wide} obstructed boxes", flush=True)
            if args.model == "hook4":
                s, x = hook_stabilizers(result)
                print(f"  lattice orbit sizes: sum {1152 // s}, maximal diagrams {1152 // x}",
                      flush=True)


if __name__ == "__main__":
    main()
