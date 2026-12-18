"""Check the core formula for nu = (2, 1^k) at C = 2. Run with sage -python.

Invocation: sage -python -B checks/check_core_formula_c2.py
Log: checks/check_core_formula_c2.log (17 December 2026, Sage 10.9).

At an L-shaped triple T = (mu, (2, 1^k); lam), where lam/mu is a vertical strip
in n = C + 1 columns, the proposed core formula is

    G_T(q, t) = F_T * G_{core(T)}(q, t, zeta_T),   core(T) = (delta_C, (2, 1^{C-1}); delta_{C+1}),

with G_{core}(q, t, zeta) the equivariant Macdonald coefficient of the core
(`UnionCorr.equivariantMacPair`), zeta_T the specialization of its torus given
by the strip data of T, and F_T the window factor. At C = 2 the core is
T* = ((2,1), (2,1); (3,2,1)). The script computes, exactly:

1. The quadratic model of the tangent cone of T* (tools/gsg_search.py): 20
   coordinates after removing a 2-dimensional vertex, 35 quadrics, and a rank-6
   torus. Its K-polynomial K_model for that torus.
2. The physical specialization, at (q, t^{-1}) as in
   `UnionCorr.evalEquivariantMacPair_physical`: the Claim K monomial
   q^2 t^10, times (1 - q)(1 - t^{-1}) for the two linear equations of the
   tangent space, times K_model, is <J_21 J_21, J_321>_{q,t}.
3. The five generators of the Weyl group S_6 x C_2 preserve K_model.
4. The 1440 lattice isomorphisms psi from the torus lattice to the lattice
   Lambda of the Pluecker weights e_I of Gr(3,6) that match the 20 weights.
5. K(P) for n = 3 from the ideal `Geo.Pideal 3` (kernel of A -> adj(B)/B_p),
   with the weights `Geo.wP`. The map phi: row_i -> e_{456} - e_{3+i},
   col_j -> e_j, beta -> e_{123456} sends the 19 weights of V' to the Pluecker
   weights other than e_{456}, and phi_*(K(P)) = psi_*(K_model) for every psi.
   This is the statement that P_3 is the cone over the Schubert divisor
   {p_456 = 0} of Gr(3,6), with B_p = p_123, B the 1 x 1 minors and A the
   2 x 2 minors.
6. `Geo.MacKIdentificationP 3` as an identity of rational functions.
7. The psi for which physical o psi^{-1} o phi equals the zeta characters of T*
   (`ZetaDefs.lean`: row_a -> (c_a + 1, f_a), col_b -> (-c_b, -l_b),
   beta -> (1, 1)) on t_ij and beta.
8. F_T := G_T / G_{T*}(q, t, zeta_T) for T* and three L-shaped triples with
   n = 3 and |lam| = 7. The two linear equations keep their plane weights
   (1, 0) and (0, 1), so G_{T*}(q, t, zeta_T) uses the torus of the model
   times the torus of those two directions.
9. The plane weights of the linear equations that cut the tangent space of
   the union correspondence out of the product of the three Hilbert scheme
   tangent spaces, at the cores of C = 2, ..., 8 (CORES). The script asserts
   that they are (1, 0) and (0, m) for m = 1, ..., C - 1, the weights that
   Corollary 6.3 (ii) of union_correspondence_note.tex (version of 7 December
   2026) gives for every C, and that StairTC.stairEq records. Their Euler
   factors give the observer factor (1 - q)(1 - t) prod_{i=1}^{C-2}
   (1 - t^{i+1}) up to a signed monomial.

Range: the triple T* for 1-7, the four triples listed in TESTS for 8, and
the seven cores in CORES for 9.
Items 1-7 do not use the Lean declarations; they recompute the objects that
the declarations name.
"""

import itertools
import sys
from pathlib import Path

from sage.all import (QQ, ZZ, FractionField, LaurentPolynomialRing, Partition,
                      PolynomialRing, SymmetricFunctions, matrix, prod, vector)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg_jets import jets  # noqa: E402
from gsg_search import compute  # noqa: E402

TSTAR = ((2, 1), (2, 1), (3, 2, 1))
TESTS = [((2, 1), (2, 1), (3, 2, 1)), ((3, 1), (2, 1), (4, 2, 1)),
         ((2, 1, 1), (2, 1), (3, 2, 1, 1)), ((2, 1), (2, 1, 1), (3, 2, 1, 1))]
CORES = [(tuple(range(C, 0, -1)), (2,) + (1,) * (C - 1), tuple(range(C + 1, 0, -1)))
         for C in range(2, 9)]


def kpoly(gens, mon, L):
    """K-polynomial of S/I for a monomial ideal, by the pivot recursion
    K(S/I) = K(S/(I + x_i)) + z^{w_i} K(S/(I : x_i))."""
    nv = len(mon)
    memo = {}

    def minimal(gs):
        gs = set(gs)
        return frozenset(a for a in gs
                         if not any(b != a and all(x <= y for x, y in zip(b, a)) for b in gs))

    def rec(gs):
        if gs in memo:
            return memo[gs]
        if not gs:
            return L(1)
        supp = [frozenset(i for i in range(nv) if a[i]) for a in gs]
        if all(s.isdisjoint(u) for s, u in itertools.combinations(supp, 2)):
            res = prod(1 - prod(mon[i] ** a[i] for i in range(nv)) for a in gs)
        else:
            i = max(range(nv), key=lambda k: sum(1 for a in gs if a[k]))
            plus = minimal([a for a in gs if not a[i]] + [tuple(int(k == i) for k in range(nv))])
            colon = minimal([tuple(a[k] - (k == i and a[k] > 0) for k in range(nv)) for a in gs])
            res = rec(plus) + mon[i] * rec(colon)
        memo[gs] = res
        return res

    return rec(minimal([tuple(m.exponents()[0]) for m in gens]))


def linear_equation_weights(triple):
    """Plane weights of the linear equations of the tangent space that are not
    linear equations of the three Hilbert scheme charts, with multiplicity."""
    from collections import Counter, defaultdict
    charts, w, forms = jets(triple)
    n = len(w)

    def ranks(fs):
        by = defaultdict(list)
        for f in fs:
            lin = {k[0]: v for k, v in f.items() if len(k) == 1}
            if lin:
                ws = {tuple(w[i]) for i in lin}
                assert len(ws) == 1
                by[ws.pop()].append(lin)
        return Counter({wt: matrix(QQ, [[l.get(i, 0) for i in range(n)] for l in ls]).rank()
                        for wt, ls in by.items()})

    chart = Counter()
    for c in charts:
        chart += ranks(list(c.commuting()))
    union = ranks(forms)
    assert not chart - union
    return sorted((union - chart).elements())


def push(f, M, L):
    """Apply the integer matrix M (rows: images of the basis) to the exponents of f."""
    return sum((c * L.monomial(*map(int, vector(ZZ, m.exponents()[0]) * M))
                for c, m in zip(f.coefficients(), f.monomials())), L(0))


def col_len(p, j):
    return sum(1 for x in p if x > j)


def strip_data(mu, lam):
    """Columns c_a (increasing), first rows f_a and last rows l_a of the strip."""
    mu = list(mu) + [0] * (len(lam) - len(mu))
    assert all(0 <= lam[r] - mu[r] <= 1 for r in range(len(lam))), "not a vertical strip"
    cols = sorted({mu[r] for r in range(len(lam)) if lam[r] > mu[r]})
    return cols, [col_len(mu, c) for c in cols], [col_len(lam, c) - 1 for c in cols]


def zeta_matrix(mu, lam):
    cols, f, l = strip_data(mu, lam)
    assert len(cols) == 3
    return matrix(ZZ, [[cols[a] + 1, f[a]] for a in range(3)]
                  + [[-cols[b], -l[b]] for b in range(3)] + [[1, 1]])


def main():
    # 1. The quadratic model and its torus.
    row = compute(TSTAR, details=True)
    X = matrix(ZZ, row["torus_weights"])
    n = X.nrows()
    print("1. model:", row["coordinates"], "coordinates,", row["quadrics"], "quadrics, vertex",
          row["vertex_dim"], ", torus rank", row["rank"], ", Weyl group order", row["gwg_order"])
    R = PolynomialRing(QQ, n, "x", order="degrevlex")
    x = R.gens()
    I = R.ideal([sum(QQ(c) * x[int(i)] * x[int(j)] for c, i, j in f["terms"]) for f in row["forms"]])
    lms = [g.lm() for g in I.groebner_basis()]
    assert all(m.degree() == 2 and max(m.exponents()[0]) == 1 for m in lms)
    Lz = LaurentPolynomialRing(ZZ, 6, "z")
    K = kpoly(lms, [Lz.monomial(*map(int, X[i])) for i in range(n)], Lz)
    print("   dimension", I.dimension(), "; K_model has", len(K.monomials()), "terms")

    # 2. Physical specialization.
    Psol = X.change_ring(QQ).solve_right(matrix(QQ, [list(p) + [1] for p in row["plane_weights"]]))
    assert all(c in ZZ for c in Psol.list())
    B = FractionField(PolynomialRing(QQ, "q,t"))
    q, t = B.gens()

    def at(f, s):
        """Evaluate z^v at q^{(v s)_0} t^{-(v s)_1}."""
        total = B(0)
        for c, m in zip(f.coefficients(), f.monomials()):
            a, b = vector(ZZ, m.exponents()[0]) * s
            total += B(c) * q ** int(a) * t ** int(-b)
        return total

    J = SymmetricFunctions(B).macdonald(q=q, t=t).J()

    def G(mu, nu, lam):
        return (J(Partition(mu)) * J(Partition(nu))).scalar_qt(J(Partition(lam)), q=q, t=t)

    assert G([1], [2], [2, 1]) == (1 - q) ** 2 * (1 - t) ** 2 * (1 - q ** 2) * (1 - q * t ** 2)
    linear = (1 - q) * (1 - t ** -1)
    Gcore = lambda s: q ** 2 * t ** 10 * linear * at(K, s)
    phys = Psol.matrix_from_columns([0, 1])
    print("2. physical specialization equals G_T*:", Gcore(phys) == G(*TSTAR))

    # 3. Weyl group generators.
    inv = []
    for g in row["normalizer_lifts"]:
        A = X.change_ring(QQ).solve_right(X.matrix_from_rows(g["perm"]).change_ring(QQ))
        assert all(a in ZZ for a in A.list())
        inv.append(push(K, A.change_ring(ZZ), Lz) == K)
    print("3. K_model invariant under the", len(inv), "Weyl group generators:", all(inv))

    # 4. Isomorphisms with the Pluecker weight lattice.
    E = {S: tuple(int(i in S) for i in range(6)) for S in itertools.combinations(range(6), 3)}
    Ev = {v: S for S, v in E.items()}
    unit = [next(i for i in range(n) if list(X[i]) == [int(k == j) for k in range(6)]) for j in range(6)]
    assert unit == sorted(unit)
    isos = []

    def extend(assign):
        k = len(assign)
        M = matrix(ZZ, [E[S] for S in assign] + [[0] * 6] * (6 - k))
        seen = set()
        for i in range(n):
            if any(X[i, j] for j in range(k, 6)):
                continue
            v = tuple(X[i] * M)
            if v not in Ev or v in seen:
                return
            seen.add(v)
        if k == 6:
            isos.append(M)
            return
        for S in E:
            if S not in assign:
                extend(assign + [S])

    extend([])
    print("4. lattice isomorphisms matching the 20 weights with the Pluecker weights:", len(isos))

    # 5. K(P) for n = 3.
    names = ([f"A{i}{j}" for i in range(3) for j in range(3)]
             + [f"B{j}{i}" for j in range(3) for i in range(3)] + ["Bp"])
    Ru = PolynomialRing(QQ, names + ["u"], order="degrevlex")
    v = dict(zip(names + ["u"], Ru.gens()))
    Bm = matrix(Ru, 3, 3, lambda j, i: v[f"B{j}{i}"])
    adj = Bm.adjugate()
    P = Ru.ideal([v[f"A{i}{j}"] - v["u"] * adj[i, j] for i in range(3) for j in range(3)]
                 + [Bm.det(), v["u"] * v["Bp"] - 1]).elimination_ideal([v["u"]])
    R19 = PolynomialRing(QQ, names, order="degrevlex")
    P = R19.ideal([R19(str(f)) for f in P.gens()])

    def wP(name):
        w = [0] * 7
        if name == "Bp":
            w = [-1, -1, -1, -1, -1, -1, 2]
        elif name[0] == "A":
            w[int(name[1])] += 1
            w[3 + int(name[2])] += 1
        else:
            j, i = int(name[1]), int(name[2])
            w[6] += 1
            w[i] -= 1
            w[3 + j] -= 1
        return w

    W7 = [wP(s) for s in names]
    L7 = LaurentPolynomialRing(ZZ, "r0,r1,r2,c0,c1,c2,b")
    lmsP = [g.lm() for g in P.groebner_basis()]
    KP = kpoly(lmsP, [L7.monomial(*w) for w in W7], L7)
    e = lambda *idx: vector(ZZ, [int(k in idx) for k in range(6)])
    phi = matrix(ZZ, [e(3, 4, 5) - e(3 + i) for i in range(3)] + [e(j) for j in range(3)]
                 + [e(0, 1, 2, 3, 4, 5)])
    images = {tuple(vector(ZZ, w) * phi) for w in W7}
    Le = LaurentPolynomialRing(ZZ, 6, "y")
    KPe = push(KP, phi, Le)
    good = [M for M in isos if push(K, M, Le) == KPe]
    print("5. Pideal 3: dimension", P.dimension(), ", prime", P.is_prime(), "; K(P) has",
          len(KP.monomials()), "terms")
    print("   phi maps the 19 weights onto the Pluecker weights other than e_456:",
          len(images) == 19 and set(E.values()) - images == {E[(3, 4, 5)]})
    print("   psi with psi_*(K_model) = phi_*(K(P)):", len(good), "of", len(isos))

    # 6. MacKIdentificationP 3.
    F = FractionField(PolynomialRing(QQ, "r0,r1,r2,c0,c1,c2,b"))
    r, c, b = F.gens()[:3], F.gens()[3:6], F.gens()[6]
    Mij = lambda i, j: r[i] * c[j]
    tonq = 1 / b
    gMac = sum(prod((1 - tonq * Mij(i, j)) / (1 - Mij(i, j)) for i in range(3))
               * prod((1 - tonq * c[i] / c[j]) / (1 - c[i] / c[j]) for i in range(3) if i != j)
               for j in range(3))
    Un = prod((1 - Mij(i, j)) if j <= i else (1 - 1 / Mij(i, j)) for i in range(3) for j in range(3))
    D = prod(Mij(i, i) for i in range(3))
    PMac = Un * (tonq ** -2 * gMac * (1 - tonq ** 2 * D) - (1 - tonq ** 3 * D))
    expEW = prod(1 / Mij(i, j) for i in range(3) for j in range(3) if i < j) * D ** 2 * b ** -5
    KPf = sum(F(cf) * prod(g ** int(k) for g, k in zip(F.gens(), m.exponents()[0]))
              for cf, m in zip(KP.coefficients(), KP.monomials()))
    print("6. MacKIdentificationP 3 (eps = -1):", PMac == -expEW * KPf)

    # 7. Compatibility of phi with the physical map of T*.
    zstar = zeta_matrix(TSTAR[0], TSTAR[2])
    spans = [vector(ZZ, [int(k == i) for k in range(3)] + [int(k == j) for k in range(3)] + [0])
             for i in range(3) for j in range(3)] + [vector(ZZ, [0] * 6 + [1])]
    match = [M for M in good
             if all(w * (phi.change_ring(QQ) * M.change_ring(QQ).inverse() * phys) == w * zstar
                    for w in spans)]
    print("7. psi with physical o psi^-1 o phi = zeta characters of T* on t_ij and beta:", len(match))

    # 8. The core formula at C = 2.
    M = match[0]

    def specialization(mu, lam):
        """The specialization zeta_T of the model torus: z -> Z^2."""
        zT = zeta_matrix(mu, lam)
        rows, targets = [], []
        for i in range(n):
            ev = tuple(X[i] * M)
            if Ev[ev] == (3, 4, 5):
                continue
            w = next(vector(ZZ, w7) for w7 in W7 if tuple(vector(ZZ, w7) * phi) == ev)
            rows.append(list(X[i]))
            targets.append(list(w * zT))
        s = matrix(QQ, rows).solve_right(matrix(QQ, targets))
        assert matrix(QQ, rows) * s == matrix(QQ, targets) and all(a in ZZ for a in s.list())
        return s

    assert specialization(TSTAR[0], TSTAR[2]) == phys
    print("8. F_T = G_T / G_T*(q, t, zeta_T):")
    for mu, nu, lam in TESTS:
        assert sum(lam) == sum(mu) + sum(nu)
        FT = G(mu, nu, lam) / Gcore(specialization(mu, lam))
        print("  ", (mu, nu, lam), "strip columns", strip_data(mu, lam)[0], ":", FT.factor())

    # 9. Linear equations of the tangent space at the cores.
    print("9. plane weights of the extra linear equations at the cores:")
    for core in CORES:
        C = len(core[0])
        weights = linear_equation_weights(core)
        assert weights == sorted([(1, 0)] + [(0, m) for m in range(1, C)]), (core, weights)
        print("  ", core, ":", weights)


if __name__ == "__main__":
    main()
