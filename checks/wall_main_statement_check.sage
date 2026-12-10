# wall_main_statement_check.sage
#
# Exact check, before formalization, of two proposed Lean statements for results of
# stanley/hidden_structure_2/wall_factorization_2.tex (main checkout, file as of 9 December 2026).
# Written 9 December 2026.  This is evidence on a finite range, not a proof.
#
# Run (from lean/stanley):
#   perl -e 'alarm shift; exec @ARGV' 7200 /usr/local/bin/sage checks/wall_main_statement_check.sage > checks/wall_main_statement_check.log 2>&1
# Environment variables (all optional):
#   WALL_MAXN_A   largest |lambda| for which the left side is also computed directly from Sage's
#                 Macdonald P basis (route A); default 10.
#   WALL_MAXN_B   largest |lambda| for the full enumeration of L-shaped triples; default 14.
#   WALL_PERTURB  '' (default, the claim as stated), or one deliberate alteration used to confirm
#                 that the check can fail: 'F1b' (Target 1b: F_e = 1 - kappa^2 M_e on the cross),
#                 'state' (the state of the one box (0,0) of mu is flipped), 'sign' (the sign of
#                 the bracket of PMacF: + instead of - before (1 - kappa^n prod M_ii)).
#
# Every definition below is transcribed from the Lean source of the library lean/stanley:
#   StanleyConj/GeoPolynomials.lean : tonq, Mij, Un, gMac, PMac
#   StanleyConj/Macdonald.lean      : macUpper, macLower, macC, macNorm, macJ, macForm, macPair
#   StanleyConj/ZetaDefs.lean       : compCol, firstRow, lastRow, compLen
#   StanleyConj/ZetaLink.lean       : LShaped, stripRow, coreLam, coreMu, v0, nuBRow, stateUMu,
#                                     stateULam, nuExt, extProdJ, obsJ
#   StanleyConj/Partition.lean      : arm c = rowLen c.1 - c.2 - 1, leg c = colLen c.2 - c.1 - 1 (in N)
#   StanleyConj/UnionGerm.lean      : hook21 k = (2, 1^k)
#   StanleyConj/KTTDefs.lean        : IsVerticalStrip, stripCols
# Cells are (row, column), both 0-based, as in Mathlib's YoungDiagram.
#
# TARGET 1 (GeoPolynomials.lean, n = 1, 2, 3, 4).  In Q(xi_0..xi_{n-1}, C_0..C_{n-1}, kappa),
#   gMac = sum_j prod_i (1 - kappa M_ij)/(1 - M_ij) * prod_{i != j} (1 - kappa C_i/C_j)/(1 - C_i/C_j),
#   M_ij = xi_i C_j,  Uall = prod_{all n^2 boxes e} (1 - M_e).
#   (1a) the reduced denominator of Uall * gMac is a monomial;
#   (1b) for every box (k, l), Uall * gMac - prod_e F_e is divisible by 1 - M_kl in the Laurent
#        ring, with Laurent quotient, where F_e = 1 - kappa M_e if e.1 = k or e.2 = l and
#        F_e = 1 - M_e otherwise.
#
# TARGET 2 (proposed Lean statement of thm:main).  For an L-shaped triple (mu, (2,1^k); lambda),
#   macPair q t P mu (hook21 k) lambda = extProdMac * obsMac * PMacF n (xi, C, kappa)
# at xi_a = q^{c_a+1} t^{-(f_a+1)}, C_b = q^{-c_b} t^{l_b+1}, kappa = t/q, exact in Q(q,t), where
#   macPair = <J_mu J_nu, J_lambda>_{q,t},  J = macC * P,  macC = prod of lower hooks,
#   extProdMac = extProdJ with jackUpper/jackLower replaced by macUpper/macLower,
#   obsMac = (1-q)(1-t) prod_{i=1}^{n-3} macLower(hook21 k, (nuBRow i, 0)),
#   PMacF = Un * (kappa^{-(n-1)} gMac (1 - kappa^{n-1} prod_i M_ii) - (1 - kappa^n prod_i M_ii)).
# Left side, two routes, both independent of the right side:
#   route A: c_mu c_nu c'_lambda [P_lambda](P_mu P_nu) from Sage's Macdonald P basis, c = prod of
#            lower hooks, c' = prod of upper hooks (|lambda| <= WALL_MAXN_A);
#   route B: the same product with [P_lambda](P_mu P_nu) from Macdonald's Pieri rule VI (6.24)(iv),
#            P_mu e_r = sum psi'_{lambda/mu} P_lambda, psi'_{lambda/mu} = prod_{s in C - R}
#            b_lambda(s)/b_mu(s), and P_(2,1^k) = e_{k+1} e_1 - psi'_{(1^{k+2})/(1^{k+1})} e_{k+2}.
#            Route B is checked against Sage's P basis below (Part 0) before it is used.
# The identity <J_mu J_nu, J_lambda> = c_mu c_nu c'_lambda [P_lambda](P_mu P_nu) is checked in
# Part 0 against the Lean definition macForm (power sums, weight z_rho prod (1-q^r)/(1-t^r)).

import os, sys, time, itertools

T_START = time.time()
PERTURB = os.environ.get('WALL_PERTURB', '')
MAXN_A = int(os.environ.get('WALL_MAXN_A', '10'))
MAXN_B = int(os.environ.get('WALL_MAXN_B', '14'))
print("wall_main_statement_check.sage   PERTURB=%r  MAXN_A=%d  MAXN_B=%d" % (PERTURB, MAXN_A, MAXN_B))
print("No random choices are made (no seed).")
sys.stdout.flush()

FAILS = []
NPASS = [0]

def report(label, ok, extra=''):
    print("%-80s %s %s" % (label, 'PASS' if ok else 'FAIL', extra))
    sys.stdout.flush()
    if ok:
        NPASS[0] += 1
    else:
        FAILS.append(label)

# ---------------------------------------------------------------- partitions (Lean conventions)

def rowLen(p, r):
    return p[r] if r < len(p) else 0

def colLen(p, c):
    return sum(1 for x in p if x > c)

def cells(p):
    return [(r, c) for r in range(len(p)) for c in range(p[r])]

def nsub(a, b):           # subtraction in N, as in Lean
    return max(0, a - b)

def arm(p, c):
    return nsub(nsub(rowLen(p, c[0]), c[1]), 1)

def leg(p, c):
    return nsub(nsub(colLen(p, c[1]), c[0]), 1)

def hook21(k):
    return (2,) + (1,) * k

RQT = PolynomialRing(QQ, ['q', 't'])
q, t = RQT.gens()
K = RQT.fraction_field()
q = K(q); t = K(t)

def macUpper(p, c):
    return 1 - q ** (arm(p, c) + 1) * t ** leg(p, c)

def macLower(p, c):
    return 1 - q ** arm(p, c) * t ** (leg(p, c) + 1)

def macC(p):
    return prod([macLower(p, c) for c in cells(p)], K(1))

def macCprime(p):
    return prod([macUpper(p, c) for c in cells(p)], K(1))

# ---------------------------------------------------------------- Sage's Macdonald P (route A)

Sym = SymmetricFunctions(K)
Pm = Sym.macdonald(q=q, t=t).P()
pp = Sym.p()
mm = Sym.m()
ee = Sym.e()

def gP_sage(mu, nu, lam):
    return (Pm(Partition(list(mu))) * Pm(Partition(list(nu)))).coefficient(Partition(list(lam)))

# ---------------------------------------------------------------- Pieri rule (route B)

def bfac(p, s):
    a, l = arm(p, s), leg(p, s)
    return (1 - q ** a * t ** (l + 1)) / (1 - q ** (a + 1) * t ** l)

def is_vstrip(mu, lam):
    if len(mu) > len(lam):
        return False
    return all(rowLen(mu, r) <= rowLen(lam, r) <= rowLen(mu, r) + 1 for r in range(len(lam)))

def psi_prime(lam, mu):
    """Macdonald VI (6.24)(iv): psi'_{lam/mu} = prod_{s in C_{lam/mu} - R_{lam/mu}} b_lam(s)/b_mu(s)."""
    skew = [c for c in cells(lam) if c[1] >= rowLen(mu, c[0])]
    Ccols = set(c[1] for c in skew)
    Rrows = set(c[0] for c in skew)
    out = K(1)
    for s in cells(mu):
        if s[1] in Ccols and s[0] not in Rrows:
            out *= bfac(lam, s) / bfac(mu, s)
    return out

def is_partition(v):
    return all(v[i] >= v[i + 1] for i in range(len(v) - 1))

def strip_partitions_between(mu, lam):
    """All partitions rho with mu <= rho <= lam (lam/mu a vertical strip)."""
    choices = [(rowLen(mu, r), rowLen(lam, r)) for r in range(len(lam))]
    out = []
    for pick in itertools.product(*[sorted(set(ch)) for ch in choices]):
        if is_partition(pick):
            out.append(tuple(x for x in pick if x > 0))
    return out

def gP_pieri(mu, k, lam):
    """[P_lam](P_mu P_(2,1^k)) for lam/mu a vertical strip of k+2 boxes."""
    s1 = (1,) * (k + 1); s2 = (1,) * (k + 2)
    cpsi = psi_prime(s2, s1)
    assert psi_prime((2,) + (1,) * k, s1) == 1
    tot = K(0)
    for rho in strip_partitions_between(mu, lam):
        if sum(rho) == sum(mu) + k + 1:
            tot += psi_prime(rho, mu) * psi_prime(lam, rho)
    return tot - cpsi * psi_prime(lam, mu)

# ---------------------------------------------------------------- Part 0: conventions

print("\n== Part 0: conventions ==")

# 0.1 Sage's P is the family IsMacdonaldP of Macdonald.lean (unitriangular in m w.r.t. dominance,
#     orthogonal for macForm) in degrees 1..4.
def zee(rho):
    from collections import Counter
    cnt = Counter(rho)
    return prod([kk ** m * factorial(m) for kk, m in cnt.items()], 1)

def macWeight(rho):
    return zee(rho) * prod([(1 - q ** r) / (1 - t ** r) for r in rho], K(1))

def macForm(f, g):
    f = pp(f); g = pp(g)
    dg = dict((tuple(r), c) for r, c in g.monomial_coefficients().items())
    return sum([c * dg.get(tuple(r), 0) * macWeight(tuple(r)) for r, c in f.monomial_coefficients().items()], K(0))

for d in range(1, 5):
    parts = Partitions(d).list()
    ok = True
    for la in parts:
        mexp = mm(Pm(la))
        for nu_, c in mexp.monomial_coefficients().items():
            if nu_ == la:
                ok = ok and (c == 1)
            elif c != 0:
                ok = ok and nu_.dominates(la) is False and la.dominates(nu_)
        for mu_ in parts:
            if mu_ != la:
                ok = ok and macForm(Pm(la), Pm(mu_)) == 0
    report("0.1 Sage P is unitriangular (dominance) and macForm-orthogonal, degree %d" % d, ok)

# 0.2 macPair (Lean: macForm(macJ mu * macJ nu, macJ lam), macJ = macC * P) equals
#     c_mu c_nu c'_lam [P_lam](P_mu P_nu), for all mu, nu, lam with |lam| = |mu| + |nu| <= 6.
cnt02 = 0; ok02 = True
for dl in range(2, 7):
    for d1 in range(1, dl):
        for mu_ in Partitions(d1):
            for nu_ in Partitions(dl - d1):
                PmPn = Pm(mu_) * Pm(nu_)
                JmJn = macC(tuple(mu_)) * macC(tuple(nu_)) * PmPn
                for la in Partitions(dl):
                    Jl = macC(tuple(la)) * Pm(la)
                    lhs = macForm(JmJn, Jl)
                    rhs = macC(tuple(mu_)) * macC(tuple(nu_)) * macCprime(tuple(la)) * PmPn.coefficient(la)
                    cnt02 += 1
                    if lhs != rhs:
                        ok02 = False
                        print("   0.2 mismatch at", mu_, nu_, la, lhs, rhs)
report("0.2 macForm(J_mu J_nu, J_lam) = c_mu c_nu c'_lam [P_lam]P_mu P_nu, %d triples, |lam|<=6" % cnt02, ok02)

# 0.3 Pieri route B: psi'_{lam/mu} = [P_lam](P_mu e_r) from Sage, all mu, r with |mu| + r <= 7.
cnt03 = 0; ok03 = True
for d in range(0, 7):
    for mu_ in Partitions(d):
        for r in range(1, 8 - d):
            prodm = Pm(mu_) * Pm(ee([r]))
            coeffs = dict((tuple(la), c) for la, c in prodm.monomial_coefficients().items())
            for la in Partitions(d + r):
                lat = tuple(la)
                expect = psi_prime(lat, tuple(mu_)) if is_vstrip(tuple(mu_), lat) else K(0)
                cnt03 += 1
                if coeffs.get(lat, K(0)) != expect:
                    ok03 = False
                    print("   0.3 mismatch at", mu_, r, la)
report("0.3 Pieri VI (6.24)(iv) agrees with Sage's P basis, %d coefficients, |mu|+r<=7" % cnt03, ok03)

# ---------------------------------------------------------------- Target 1

print("\n== Target 1: Uall * gMac (GeoPolynomials.lean) ==")

def target1(n):
    names = ['xi%d' % i for i in range(n)] + ['C%d' % i for i in range(n)] + ['kappa']
    A = PolynomialRing(QQ, names)
    xi = A.gens()[:n]; Cv = A.gens()[n:2 * n]; kap = A.gens()[2 * n]
    F = A.fraction_field()
    M = lambda i, j: F(xi[i] * Cv[j])
    gMac = F(0)
    for j in range(n):
        term = prod([(1 - kap * M(i, j)) / (1 - M(i, j)) for i in range(n)], F(1))
        term *= prod([(1 - kap * F(Cv[i]) / F(Cv[j])) / (1 - F(Cv[i]) / F(Cv[j])) for i in range(n) if i != j], F(1))
        gMac += term
    Uall = prod([1 - M(i, j) for i in range(n) for j in range(n)], F(1))
    G = Uall * gMac
    den = G.denominator()
    report("1a n=%d: reduced denominator of Uall*gMac is a monomial (den = %s)" % (n, den),
           len(den.monomials()) == 1)
    for kk in range(n):
        for ll in range(n):
            def Fe(e):
                if e[0] == kk or e[1] == ll:
                    kp = kap ** 2 if (PERTURB == 'F1b') else kap
                    return 1 - kp * M(*e)
                return 1 - M(*e)
            Fprod = prod([Fe((i, j)) for i in range(n) for j in range(n)], F(1))
            D = G - Fprod
            num, dd = D.numerator(), D.denominator()
            lin = A(1 - xi[kk] * Cv[ll])
            mono = len(dd.monomials()) == 1
            divides = (num % lin == 0)
            quo_ok = False
            if divides:
                Q = num // lin
                quo_ok = (Q * lin == num) and mono
            report("1b n=%d box (%d,%d): (1 - M_kl) | Uall*gMac - prod F_e, Laurent quotient (diff %s)"
                   % (n, kk, ll, 'nonzero' if D != 0 else 'ZERO'), mono and divides and quo_ok)

for n in range(1, 5):
    t0 = time.time()
    target1(n)
    print("   [n=%d done in %.1fs]" % (n, time.time() - t0))
    sys.stdout.flush()

# ---------------------------------------------------------------- Target 2: the Lean definitions

class Triple:
    def __init__(self, mu, lam):
        self.mu = tuple(mu); self.lam = tuple(lam)
        skew = [c for c in cells(self.lam) if c not in set(cells(self.mu))]
        self.skew = skew
        self.stripCols = sorted(set(c[1] for c in skew))      # compCol, increasing
        self.n = len(self.stripCols)
        self.k = len(skew) - 2
    def compCol(self, a):
        return self.stripCols[a]
    def firstRow(self, a):
        return colLen(self.mu, self.compCol(a))
    def lastRow(self, a):
        return colLen(self.lam, self.compCol(a)) - 1
    def compLen(self, a):
        return self.lastRow(a) - self.firstRow(a) + 1
    def stripRow(self, r):
        return rowLen(self.mu, r) < rowLen(self.lam, r)
    def v0(self):
        return self.compLen(0) if self.n > 0 else 0
    def nuBRow(self, i):
        return nsub(nsub(self.k + 1, self.v0()), i)
    def coreLam(self):
        n = self.n
        S = set((self.firstRow(i), self.compCol(j)) for i in range(n) for j in range(n) if j <= i and i != 0)
        if n > 0:
            S.add((self.lastRow(0), self.compCol(0)))
        return S
    def coreMu(self):
        n = self.n
        return set((self.lastRow(j), self.compCol(i)) for i in range(n) for j in range(n) if i < j)
    def stateUMu(self, c):
        val = (c[1] in self.stripCols) and not self.stripRow(c[0])
        return (not val) if (PERTURB == 'state' and tuple(c) == (0, 0)) else val
    def stateULam(self, c):
        base = (c[1] in self.stripCols) and not self.stripRow(c[0])
        return base or (self.n > 0 and c[1] == self.compCol(0) and self.firstRow(0) <= c[0] < self.lastRow(0))
    def nuExt(self):
        k, v0, n = self.k, self.v0(), self.n
        return [r for r in range(1, k + 1) if (k - r < v0 - 1) or (v0 + n - 3 <= k - r)]

def LShaped(mu, lam, k):
    tr = Triple(mu, lam)
    return (all(c in set(cells(lam)) for c in cells(mu)) and is_vstrip(mu, lam)
            and sum(lam) == sum(mu) + k + 2 and tr.n >= 3)

def extProdMac(tr):
    mu, lam, k = tr.mu, tr.lam, tr.k
    nu = hook21(k)
    cm = tr.coreMu(); cl = tr.coreLam()
    f1 = prod([(macUpper(mu, c) if tr.stateUMu(c) else macLower(mu, c)) for c in cells(mu) if c not in cm], K(1))
    f2 = prod([(macLower(lam, c) if tr.stateULam(c) else macUpper(lam, c)) for c in cells(lam) if c not in cl], K(1))
    f3 = prod([(macUpper(nu, (r, 0)) if (k - r < tr.v0() - 1) else macLower(nu, (r, 0))) for r in tr.nuExt()], K(1))
    return f1 * f2 * f3

def extCount(tr):
    return (len([c for c in cells(tr.mu) if c not in tr.coreMu()]) +
            len([c for c in cells(tr.lam) if c not in tr.coreLam()]) + len(tr.nuExt()))

def obsMac(tr):
    nu = hook21(tr.k)
    return (1 - q) * (1 - t) * prod([macLower(nu, (tr.nuBRow(i), 0)) for i in range(1, tr.n - 3 + 1)], K(1))

def PMacF(tr):
    n = tr.n
    kap = t / q
    xi = [q ** (tr.compCol(a) + 1) * t ** (-(tr.firstRow(a) + 1)) for a in range(n)]
    Cv = [q ** (-tr.compCol(b)) * t ** (tr.lastRow(b) + 1) for b in range(n)]
    M = lambda i, j: xi[i] * Cv[j]
    Un = prod([(1 - M(i, j)) if j <= i else (1 - M(i, j) ** (-1)) for i in range(n) for j in range(n)], K(1))
    g = K(0)
    for j in range(n):
        term = prod([(1 - kap * M(i, j)) / (1 - M(i, j)) for i in range(n)], K(1))
        term *= prod([(1 - kap * Cv[i] / Cv[j]) / (1 - Cv[i] / Cv[j]) for i in range(n) if i != j], K(1))
        g += term
    diag = prod([M(i, i) for i in range(n)], K(1))
    sgn = 1 if PERTURB == 'sign' else -1
    return Un * (kap ** (-(n - 1)) * g * (1 - kap ** (n - 1) * diag) + sgn * (1 - kap ** n * diag))

def rhs_main(tr):
    return extProdMac(tr) * obsMac(tr) * PMacF(tr)

def lhs_B(tr):
    nu = hook21(tr.k)
    return macC(tr.mu) * macC(nu) * macCprime(tr.lam) * gP_pieri(tr.mu, tr.k, tr.lam)

def lhs_A(tr):
    nu = hook21(tr.k)
    return macC(tr.mu) * macC(nu) * macCprime(tr.lam) * gP_sage(tr.mu, nu, tr.lam)

# ---------------------------------------------------------------- (2a) E_3

print("\n== (2a) extProdMac at E_3 = ((3,2,2,1),(2,1,1,1);(4,3,3,1,1,1)) ==")
E3mu, E3lam = (3, 2, 2, 1), (4, 3, 3, 1, 1, 1)
trE3 = Triple(E3mu, E3lam)
assert LShaped(E3mu, E3lam, 3) and trE3.k == 3 and trE3.n == 3
FE3_paper = ((1 - q) ** 3 * (1 - q ** 2) * (1 - t) * (1 - t ** 2) ** 2 * (1 - t ** 3) ** 2 * (1 - q ** 2 * t)
             * (1 - q ** 3 * t ** 2) * (1 - q * t ** 3) ** 2 * (1 - q ** 3 * t ** 3))
FE3_lean = extProdMac(trE3)
print("   components (c_a, f_a, l_a):", [(trE3.compCol(a), trE3.firstRow(a), trE3.lastRow(a)) for a in range(3)])
print("   number of exterior boxes in the Lean definition:", extCount(trE3))
print("   extProdMac(E_3) =", factor(FE3_lean.numerator()), "/", FE3_lean.denominator())
report("2a extProdMac(E_3) = F_{E_3} as printed in ex:E3core (14 hooks)",
       FE3_lean == FE3_paper and extCount(trE3) == 14)

# ---------------------------------------------------------------- (2b) the main identity

print("\n== (2b) macPair = extProdMac * obsMac * PMacF on L-shaped triples ==")

def lshaped_triples(N):
    out = []
    for lam in Partitions(N):
        lam = tuple(lam)
        choices = [(lam[r] - 1, lam[r]) for r in range(len(lam))]
        for pick in itertools.product(*choices):
            if not is_partition(pick):
                continue
            mu = tuple(x for x in pick if x > 0)
            s = N - sum(mu)
            if s < 3:
                continue
            if LShaped(mu, lam, s - 2):
                out.append((mu, lam, s - 2))
    return out

counts = {}
for N in range(3, MAXN_B + 1):
    trips = lshaped_triples(N)
    t0 = time.time(); nok = 0; nA = 0
    for (mu, lam, k) in trips:
        tr = Triple(mu, lam)
        r = rhs_main(tr)
        lB = lhs_B(tr)
        ok = (lB == r)
        tag = "B"
        if N <= MAXN_A:
            lA = lhs_A(tr)
            ok = ok and (lA == lB)
            tag = "A,B"
            nA += 1
        label = "2b |lam|=%d mu=%s nu=%s lam=%s n=%d [LHS %s]" % (N, mu, hook21(k), lam, tr.n, tag)
        if not ok:
            print("   LHS(B) =", lB)
            if N <= MAXN_A:
                print("   LHS(A) =", lA)
            print("   RHS    =", r)
            if r != 0:
                print("   LHS(B)/RHS =", factor(lB / r) if lB != 0 else 0)
        report(label, ok)
        nok += ok
    counts[N] = (len(trips), nok, nA)
    print("   [|lam|=%d: %d L-shaped triples, %d pass, %d with route A, %.1fs]" % (N, len(trips), nok, nA, time.time() - t0))
    sys.stdout.flush()

# E_3 and the staircases T_C = (delta_C, (2,1^{C-1}); delta_{C+1}), C = 2, 3, 4 (|lam| = 6, 10, 15)
print("\n== (2b) extra cases: E_3 and staircases ==")
extra = [(E3mu, E3lam)] + [(tuple(range(C, 0, -1)), tuple(range(C + 1, 0, -1))) for C in (2, 3, 4)]
for (mu, lam) in extra:
    tr = Triple(mu, lam)
    t0 = time.time()
    assert LShaped(mu, lam, tr.k)
    r = rhs_main(tr); lB = lhs_B(tr)
    ok = (lB == r)
    if not ok:
        print("   LHS(B) =", lB); print("   RHS =", r)
    report("2b extra mu=%s nu=%s lam=%s n=%d |lam|=%d [LHS B]" % (mu, hook21(tr.k), lam, tr.n, sum(lam)), ok,
           "(%.1fs)" % (time.time() - t0))

print("\n== summary ==")
for N in sorted(counts):
    print("   |lam| = %2d : %4d L-shaped triples, %4d pass, %4d also by route A" % ((N,) + counts[N]))
print("PASS: %d   FAIL: %d   total time %.1fs" % (NPASS[0], len(FAILS), time.time() - T_START))
if FAILS:
    print("first failure:", FAILS[0])
    sys.exit(1)
print("ALL PASS")
