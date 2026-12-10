# macdonald_conventions.sage
#
# Date: 2026-12-05.
# Run:  cd <this directory> && timeout 3000 /usr/local/bin/sage macdonald_conventions.sage
#       MAXN=6 timeout 3000 sage macdonald_conventions.sage      (larger range)
#       PERTURB=<name> sage macdonald_conventions.sage           (self-test, must FAIL)
#           PERTURB in {t2n, swapqt_lower, gamma_flip, wt1, swap_weight}
#
# WHAT IS TESTED.  The Lean definitions in ../StanleyConj/{Partition,SymFun,Schur,Macdonald,
# Jack,StanleyDiagram,Conjectures}.lean are transcribed (not textbook formulas) and run in
# exact arithmetic over Q(q,t) and Q(alpha).  Conventions as in the Lean files:
#   * Lambda = F[p_1,p_2,...]; a symmetric function is a dict {rho: coeff}, rho a partition
#     (tuple, descending) standing for p_rho.
#   * cell (i,j): row i, column j, from 0.  arm = rowLen(i)-j-1, leg = colLen(j)-i-1.
#   * macWeight(rho) = z_rho prod_parts (1-q^k)/(1-t^k);  jackWeight(rho) = z_rho alpha^l(rho).
#   * IsOrthoTriangular: P_lam homogeneous of degree |lam|; N=|lam| variables, p_k -> sum x_i^k;
#       coeff of x^lam = 1; coeff of x^mu (mu a partition of |lam|) nonzero => mu <= lam dominance;
#       form(P_lam,P_mu)=0 for lam != mu.
#   * macLower = 1-q^a t^(l+1), macUpper = 1-q^(a+1) t^l, macC = prod macLower,
#     J = macC*P, bddJ = J/(1-t)^|lam|, bddPair(lam,mu,nu) = <bddJ lam * bddJ mu, bddJ nu>_{q,t}.
#   * bendali_daddario_2404_03904v2_conj_3_nonnegativity: bddPair is a polynomial in
#     alpha=(1-q)/(1-t), gamma=t-1 with coefficients in N;
#     equivalently substitute q=1+gamma*alpha, t=1+gamma.
#   * stanley_conj_8_5_macdonald_c1_common_diagram_exists: for lrCoeff(mu,nu,lam)=1 there is a
#     diagram D (state U/L per cell of
#     mu, nu, lam) with weight 0 = #L(mu)+#L(nu)-#L(lam), such that value(D) (cells of mu,nu: hook of
#     the state; cells of lam: hook of the OPPOSITE state) equals the Jack pair <J_mu J_nu, J_lam>_alpha
#     with Jack hooks and, for the same D, the Macdonald pair <J_mu J_nu, J_lam>_{q,t} with Macdonald hooks.
#
# CHECKS (all exact; sizes up to MAXN, default 6):
#   0. lrCoeff: Lean's Jacobi-Trudi/Newton/hallForm transcription vs Sage's Schur functions.
#   1. P_lam(q,t) (and Jack P_lam(alpha)) solved from the Lean linear conditions in the p-basis;
#      uniqueness (square system of full rank); all Lean conditions re-verified, orthogonality for ALL
#      pairs lam != mu of the same size.
#   2. P, J compared with Sage's built-in macdonald().P(), .J() (and jack(t=alpha).P(), .J()).
#   3. all triples |lam|+|mu|=|nu|<=MAXN (empty partitions included): bddPair after q=1+g*a, t=1+g is a
#      polynomial in a,g with nonnegative integer coefficients; at g=0 it equals the Jack pair.
#   4. all triples with lrCoeff=1, |lam|<=MAXN: exists weight-0 diagram D matching both Jack and
#      Macdonald pairs.
#
# A finite check is evidence, not a proof.  Exit status is nonzero if any case fails.

import os, sys, time, itertools
from sage.all import *

MAXN = int(os.environ.get('MAXN', '6'))
PERTURB = os.environ.get('PERTURB', 'none')
print("MAXN =", MAXN, " PERTURB =", PERTURB, " (no randomness used)")
T0 = time.time()
FAILS = []
COUNTS = {}

def record(check, ok, msg):
    COUNTS.setdefault(check, [0, 0])
    COUNTS[check][0 if ok else 1] += 1
    print("%s %s %s" % ("PASS" if ok else "FAIL", check, msg))
    if not ok:
        FAILS.append((check, msg))

# ---------------------------------------------------------------- fields
Rqt = PolynomialRing(QQ, 'q,t')
K = FractionField(Rqt)
q, t = K.gens()
Rq, Rt = Rqt.gens()
Ra1 = PolynomialRing(QQ, 'a')
Ka = FractionField(Ra1)
al = Ka.gen()

# ---------------------------------------------------------------- partitions (Partition.lean)
def parts(n):
    return sorted([tuple(p) for p in Partitions(n)])      # ascending lex (refines dominance)
def rowlen(mu, i):
    return mu[i] if i < len(mu) else 0
def collen(mu, j):
    return sum(1 for x in mu if x > j)
def cells(mu):
    return [(i, j) for i in range(len(mu)) for j in range(mu[i])]
def arm(mu, c):
    return rowlen(mu, c[0]) - c[1] - 1
def leg(mu, c):
    return collen(mu, c[1]) - c[0] - 1
def domle(mu, lam):                    # YoungDiagram.DomLE mu lam
    if sum(mu) != sum(lam):
        return False
    L = max(len(mu), len(lam)) + 1
    return all(sum(rowlen(mu, i) for i in range(k)) <= sum(rowlen(lam, i) for i in range(k))
               for k in range(L + 1))
def zee(rho):
    r = 1
    for k in set(rho):
        m = rho.count(k)
        r *= k**m * factorial(m)
    return r

# ---------------------------------------------------------------- weights / hooks
def mac_weight(rho):
    r = K(zee(rho))
    for k in rho:
        if PERTURB == 'swap_weight':
            r *= (1 - t**k) / (1 - q**k)
        else:
            r *= (1 - q**k) / (1 - t**k)
    return r
def jack_weight(rho):
    return Ka(zee(rho)) * al**len(rho)

def macLower(lam, c, qq=Rq, tt=Rt):
    a, l = arm(lam, c), leg(lam, c)
    if PERTURB == 'swapqt_lower':
        return 1 - qq**l * tt**(a + 1)
    return 1 - qq**a * tt**(l + 1)
def macUpper(lam, c, qq=Rq, tt=Rt):
    return 1 - qq**(arm(lam, c) + 1) * tt**leg(lam, c)
def macC(lam):
    r = Rqt(1)
    for c in cells(lam):
        r *= macLower(lam, c)
    return r
def jackLower(lam, c):
    return Ra1(leg(lam, c) + 1) + arm(lam, c) * Ra1.gen()
def jackUpper(lam, c):
    return Ra1(leg(lam, c)) + (arm(lam, c) + 1) * Ra1.gen()
def jackC(lam):
    r = Ra1(1)
    for c in cells(lam):
        r *= jackLower(lam, c)
    return r

# ---------------------------------------------------------------- symmetric functions as p-dicts
def pmul(A, B):
    out = {}
    for r1, c1 in A.items():
        for r2, c2 in B.items():
            r = tuple(sorted(r1 + r2, reverse=True))
            out[r] = out.get(r, 0) + c1 * c2
    return out
def mulall(xs):
    r = 1
    for x in xs:
        r = r * x
    return r
def pscale(A, s):
    return {r: c * s for r, c in A.items()}
def pform(w, A, B):                    # diagForm: sum over supp(A) of A*B*w
    return sum((c * B.get(r, 0) * w(r) for r, c in A.items() if r in B), 0)

# ---------------------------------------------------------------- monCoeff (SymFun.lean)
_moncache = {}
def moncoeff_matrix(n, F):
    """M[mu][rho] = coeff of x^mu in p_rho evaluated in N=n variables, p_k -> sum x_i^k."""
    key = (n, F)
    if key in _moncache:
        return _moncache[key]
    R = PolynomialRing(QQ, 'x', n)
    xs = R.gens()
    ps = {k: sum(x**k for x in xs) for k in range(1, n + 1)}
    P = parts(n)
    polys = {}
    for rho in P:
        f = R(1)
        for k in rho:
            f *= ps[k]
        polys[rho] = f
    M = {}
    for mu in P:
        e = list(mu) + [0] * (n - len(mu))
        mon = R.monomial(*e)
        for rho in P:
            M[(mu, rho)] = polys[rho].monomial_coefficient(mon)
    _moncache[key] = M
    return M

def moncoeff(n, mu, A, F):
    M = moncoeff_matrix(n, F)
    return sum((c * M[(mu, rho)] for rho, c in A.items()), F(0))

# ---------------------------------------------------------------- solve the Lean conditions
def literal_system(n, lam, fam, F, weight):
    """The square linear system in the unknowns c_rho (P_lam = sum_rho c_rho p_rho, rho |- n):
       coeff of x^lam = 1; coeff of x^mu = 0 for mu not <= lam; <P_lam, P_mu> = 0 for mu < lam strictly
       (P_mu already known, partitions processed in ascending lex order)."""
    P = parts(n)
    M = moncoeff_matrix(n, F)
    rows, rhs = [], []
    for mu in P:
        if mu == lam:
            rows.append([F(M[(mu, rho)]) for rho in P]); rhs.append(F(1))
        elif not domle(mu, lam):
            rows.append([F(M[(mu, rho)]) for rho in P]); rhs.append(F(0))
        else:
            rows.append([fam[mu].get(rho, F(0)) * weight(rho) for rho in P]); rhs.append(F(0))
    return rows, rhs

def solve_family(nmax, F, weight, literal_max):
    """Solve the Lean conditions.  For n <= literal_max the full square system (p(n) unknowns) is solved
    directly over F.  For all n the same conditions are solved after the exact change of unknowns
    c = Mm^{-1} a (a = coefficients of the monomial basis m_mu, Mm = matrix of coeff of x^mu in p_rho):
    a_lam = 1, a_mu = 0 for mu not <= lam are then fixed, the unknowns are a_mu for mu < lam strictly and
    the equations are <P_lam, P_nu> = 0 for nu < lam strictly.  The two solutions are compared for n <= literal_max.
    Correctness of the final family does not rest on either solver: verify_lean_conditions re-checks it."""
    fam = {(): {(): F(1)}}
    for n in range(1, nmax + 1):
        P = parts(n)
        M = moncoeff_matrix(n, F)
        Mm = matrix(QQ, len(P), len(P), lambda i, j: M[(P[i], P[j])])
        Minv = Mm.inverse()
        for lam in P:                      # ascending lex: dominated partitions come first
            below = [mu for mu in P if mu != lam and domle(mu, lam)]
            def pvec(mu):
                j = P.index(mu)
                return {P[r]: F(Minv[r, j]) for r in range(len(P)) if Minv[r, j] != 0}
            base = pvec(lam)
            cols = [pvec(mu) for mu in below]
            if below:
                A = matrix(F, [[pform(weight, c, fam[nu]) for c in cols] for nu in below])
                bvec = vector(F, [-pform(weight, base, fam[nu]) for nu in below])
                sol = A.solve_right(bvec)
            else:
                sol = []
            res = dict(base)
            for a, c in zip(sol, cols):
                for r, v in c.items():
                    res[r] = res.get(r, F(0)) + a * v
            fam[lam] = {r: v for r, v in res.items() if v != 0}
            if n <= literal_max:
                rows, rhs = literal_system(n, lam, fam, F, weight)
                lit = matrix(F, rows).solve_right(vector(F, rhs))
                litd = {rho: lit[i] for i, rho in enumerate(P) if lit[i] != 0}
                if litd != fam[lam]:
                    print("MISMATCH literal vs reduced solve", lam)
                    fam[lam] = litd
                    FAILS.append(('1.literal_vs_reduced', lam))
    return fam

def literal_rank_at_point(fam, nmax, F, weight, ev):
    """Rank of the literal square system, entries evaluated at a point by ev (an exact rational point).
    Full rank at one point implies the determinant is a nonzero element of F, so the solution is unique."""
    out = {}
    for n in range(1, nmax + 1):
        P = parts(n)
        for lam in P:
            rows, rhs = literal_system(n, lam, fam, F, weight)
            out[lam] = (matrix(QQ, [[ev(x) for x in r] for r in rows]).rank(), len(P))
    return out

def verify_lean_conditions(fam, nmax, F, weight):
    """IsOrthoTriangular, evaluated directly: returns list of violations."""
    bad = []
    for n in range(1, nmax + 1):
        P = parts(n)
        for lam in P:
            if moncoeff(n, lam, fam[lam], F) != 1:
                bad.append(('monic', lam))
            for mu in P:
                if moncoeff(n, mu, fam[lam], F) != 0 and not domle(mu, lam):
                    bad.append(('triangular', lam, mu))
            for mu in P:
                if mu != lam and pform(weight, fam[lam], fam[mu]) != 0:
                    bad.append(('orthogonal', lam, mu))
    return bad

# ================================================================ CHECK 0: lrCoeff (Schur.lean)
def lean_lrcoeff_table(nmax):
    """Transcribe hFun (Newton), schur (Jacobi-Trudi det), hallForm, lrCoeff."""
    R = PolynomialRing(QQ, ['p%d' % k for k in range(1, nmax + 1)])
    pv = {k: R.gen(k - 1) for k in range(1, nmax + 1)}
    hF = {0: R(1)}
    for n in range(0, nmax):
        hF[n + 1] = QQ(1) / (n + 1) * sum(pv[r + 1] * hF[n - r] for r in range(n + 1))
    def hInt(k):
        return R(0) if k < 0 else hF[k]
    def schur(lam):
        L = len(lam)
        if L == 0:
            return R(1)
        return matrix(R, L, L, lambda i, j: hInt(lam[i] - i + j)).det()
    def todict(f):
        d = {}
        for e, c in f.dict().items():
            rho = []
            for k, m in enumerate(e):
                rho += [k + 1] * m
            d[tuple(sorted(rho, reverse=True))] = c
        return d
    sd = {}
    for n in range(0, nmax + 1):
        for lam in parts(n):
            sd[lam] = todict(schur(lam))
    return sd

Sym = SymmetricFunctions(QQ)
s_sage = Sym.s()
def lr_lean(sd, mu, nu, lam):
    return pform(lambda r: zee(r), pmul(sd[mu], sd[nu]), sd[lam])

t1 = time.time()
sd = lean_lrcoeff_table(MAXN)
LR = {}
ok0 = True
n0 = 0
for a in range(0, MAXN + 1):
    for b in range(0, MAXN + 1 - a):
        for mu in parts(a):
            for nu in parts(b):
                prod = s_sage(list(mu)) * s_sage(list(nu))
                for lam in parts(a + b):
                    v = lr_lean(sd, mu, nu, lam)
                    LR[(mu, nu, lam)] = v
                    w = prod.coefficient(list(lam)) if lam else prod.coefficient([])
                    n0 += 1
                    if v != w:
                        ok0 = False
                        record('0.lrCoeff', False, "mu=%s nu=%s lam=%s lean=%s sage=%s" % (mu, nu, lam, v, w))
# also: lrCoeff of triples with mismatched sizes is 0 (Hall form pairs only equal degrees)
record('0.lrCoeff', ok0, "Lean transcription == Sage on all %d triples with |mu|+|nu|=|lam|<=%d (%.1fs)" % (n0, MAXN, time.time() - t1))

# ================================================================ CHECK 1: solve Lean conditions
t1 = time.time()
LITMAX = int(os.environ.get('LITMAX', '5'))     # full square system solved over Q(q,t) up to this size
famQ = solve_family(MAXN, K, mac_weight, LITMAX)
print("   (full literal square system solved over Q(q,t) for |lam|<=%d and equal to the reduced solve; %.1fs)" % (min(LITMAX, MAXN), time.time() - t1))
ranksQ = literal_rank_at_point(famQ, MAXN, K, mac_weight, lambda x: x(2, 3))
for lam, (rk, sz) in sorted(ranksQ.items(), key=lambda x: (sum(x[0]), x[0])):
    record('1.mac_unique', rk == sz, "lam=%s literal system evaluated at (q,t)=(2,3) has rank %d / %d" % (lam, rk, sz))
bad = verify_lean_conditions(famQ, MAXN, K, mac_weight)
for n in range(1, MAXN + 1):
    npairs = len(parts(n)) * (len(parts(n)) - 1)
    bn = [b for b in bad if sum(b[1]) == n]
    record('1.mac_conditions', not bn, "n=%d: %d partitions, monic+triangular+orthogonality for all %d ordered pairs lam!=mu, violations=%s (time %.1fs)" % (n, len(parts(n)), npairs, bn[:3], time.time() - t1))
# Jack
famJ = solve_family(MAXN, Ka, jack_weight, LITMAX)
ranksJ = literal_rank_at_point(famJ, MAXN, Ka, jack_weight, lambda x: x(7))
for lam, (rk, sz) in sorted(ranksJ.items(), key=lambda x: (sum(x[0]), x[0])):
    record('1.jack_unique', rk == sz, "lam=%s literal system evaluated at alpha=7 has rank %d / %d" % (lam, rk, sz))
badJ = verify_lean_conditions(famJ, MAXN, Ka, jack_weight)
for n in range(1, MAXN + 1):
    bn = [b for b in badJ if sum(b[1]) == n]
    record('1.jack_conditions', not bn, "n=%d: violations=%s" % (n, bn[:3]))
print("check 1 time %.1fs" % (time.time() - t1))

# ================================================================ CHECK 2: vs Sage built-ins
t1 = time.time()
SymK = SymmetricFunctions(K)
pK = SymK.p()
Mac = SymK.macdonald(q=q, t=t)
MP, MJ = Mac.P(), Mac.J()
def sage_pdict(x):
    return {tuple(k): v for k, v in pK(x).monomial_coefficients().items()}
def mac_J_mine(lam):
    cl = macC(lam)                                  # element of Q[q,t], from the Lean macLower
    return pscale(famQ[lam], K(cl))
for n in range(1, MAXN + 1):
    for lam in parts(n):
        sp = sage_pdict(MP(list(lam)))
        record('2.mac_P', sp == famQ[lam], "lam=%s" % (lam,))
        sj = sage_pdict(MJ(list(lam)))
        record('2.mac_J', sj == mac_J_mine(lam), "lam=%s" % (lam,))
SymA = SymmetricFunctions(Ka)
pA = SymA.p()
Jk = SymA.jack(t=al)
JP, JJ = Jk.P(), Jk.J()
def sage_pdict_a(x):
    return {tuple(k): v for k, v in pA(x).monomial_coefficients().items()}
for n in range(1, MAXN + 1):
    for lam in parts(n):
        record('2.jack_P', sage_pdict_a(JP(list(lam))) == famJ[lam], "lam=%s" % (lam,))
        record('2.jack_J', sage_pdict_a(JJ(list(lam))) == pscale(famJ[lam], Ka(jackC(lam))), "lam=%s" % (lam,))
# norms (Lean docstrings macNorm / jackNorm): <J_lam, J_lam> = prod_cells hookU * hookL
for n in range(1, MAXN + 1):
    for lam in parts(n):
        Jm = pscale(famQ[lam], K(macC(lam)))
        nm = mulall([K(macUpper(lam, c) * macLower(lam, c)) for c in cells(lam)])
        record('2.mac_norm', pform(mac_weight, Jm, Jm) == nm, "lam=%s  <J,J>_{q,t} == prod hU*hL" % (lam,))
        Jj = pscale(famJ[lam], Ka(jackC(lam)))
        nj = mulall([Ka(jackUpper(lam, c) * jackLower(lam, c)) for c in cells(lam)])
        record('2.jack_norm', pform(jack_weight, Jj, Jj) == nj, "lam=%s  <J,J>_alpha == prod h*hl" % (lam,))
print("check 2 time %.1fs" % (time.time() - t1))

# ================================================================ pairings
def bddJ(lam):
    n = sum(lam)
    e = 2 * n if PERTURB == 't2n' else n
    return pscale(famQ[lam], K(macC(lam)) / (1 - t)**e) if n > 0 else {(): K(1)}
def macJ(lam):
    return pscale(famQ[lam], K(macC(lam))) if sum(lam) > 0 else {(): K(1)}
def jackJ(lam):
    return pscale(famJ[lam], Ka(jackC(lam))) if sum(lam) > 0 else {(): Ka(1)}

BJ = {lam: bddJ(lam) for n in range(0, MAXN + 1) for lam in parts(n)}
MJd = {lam: macJ(lam) for n in range(0, MAXN + 1) for lam in parts(n)}
JJd = {lam: jackJ(lam) for n in range(0, MAXN + 1) for lam in parts(n)}

# ================================================================ CHECK 3
t1 = time.time()
Rag = PolynomialRing(QQ, 'a,g')
Kag = FractionField(Rag)
a_, g_ = Rag.gens()
qv = 1 + g_ * a_
tv = (1 - g_) if PERTURB == 'gamma_flip' else (1 + g_)
def to_ag(f):
    f = K(f)
    return Kag(f.numerator()(qv, tv)) / Kag(f.denominator()(qv, tv))
npos = 0; ntot = 0
for c in range(0, MAXN + 1):
    for a in range(0, c + 1):
        b = c - a
        for lam in parts(a):
            for mu in parts(b):
                prod = pmul(BJ[lam], BJ[mu])
                jprod = pmul(JJd[lam], JJd[mu])
                for nu in parts(c):
                    val = pform(mac_weight, prod, BJ[nu])
                    r = to_ag(val)
                    ntot += 1
                    ok = r.denominator().is_constant()
                    why = ''
                    if ok:
                        poly = Rag(r)
                        coeffs = poly.coefficients()
                        ok = all(x in ZZ and x >= 0 for x in coeffs)
                        if not ok:
                            why = 'poly with non-(nonneg integer) coefficient: %s' % poly
                        else:
                            # gamma = 0 : Jack pairing
                            at0 = Ka(poly(al, 0)) if poly != 0 else Ka(0)
                            jp = pform(jack_weight, jprod, JJd[nu])
                            if at0 != jp:
                                ok = False
                                why = 'gamma=0 value %s != Jack pair %s' % (at0, jp)
                    else:
                        why = 'not a polynomial, denominator %s' % r.denominator()
                    if ok:
                        npos += 1
                        record('3.bdd', True, "lam=%s mu=%s nu=%s" % (lam, mu, nu))
                    else:
                        record('3.bdd', False, "lam=%s mu=%s nu=%s: %s" % (lam, mu, nu, why))
print("3.bdd range summary:", "bendali_daddario_2404_03904v2_conj_3_nonnegativity polynomiality+positivity and gamma=0 == Jack pair: %d/%d triples (|lam|+|mu|=|nu|<=%d) (%.1fs)" % (npos, ntot, MAXN, time.time() - t1))
# a few sample values
for (lam, mu, nu) in [((1,), (1,), (2,)), ((1,), (1,), (1, 1)), ((1,), (2,), (2, 1))]:
    if sum(nu) <= MAXN:
        r = to_ag(pform(mac_weight, pmul(BJ[lam], BJ[mu]), BJ[nu]))
        print("   sample: <bddJ%s bddJ%s, bddJ%s> = %s" % (lam, mu, nu, r))

# ================================================================ CHECK 4
t1 = time.time()
def diagram_search(mu, nu, lam, Jv, Mv):
    cm = [(0, mu, c) for c in cells(mu)] + [(0, nu, c) for c in cells(nu)]
    cl = [(1, lam, c) for c in cells(lam)]
    allc = cm + cl
    jh = {}; mh = {}
    for k, (kind, sh, c) in enumerate(allc):
        jh[k] = (jackUpper(sh, c), jackLower(sh, c))
        mh[k] = (macUpper(sh, c), macLower(sh, c))
    nm = len(cm)
    target_wt = 1 if PERTURB == 'wt1' else 0
    n_wt0 = 0; n_jack = 0; n_both = 0; first = None
    for st in itertools.product((0, 1), repeat=len(allc)):      # 0 = U, 1 = L
        wt = sum(st[:nm]) - sum(st[nm:])
        if wt != target_wt:
            continue
        n_wt0 += 1
        jv = Ra1(1)
        for k, s in enumerate(st):
            use = s if k < nm else 1 - s            # lam cells: OPPOSITE state's hook
            jv *= jh[k][use]
        if Ka(jv) != Jv:
            continue
        n_jack += 1
        mv = Rqt(1)
        for k, s in enumerate(st):
            use = s if k < nm else 1 - s
            mv *= mh[k][use]
        if K(mv) == Mv:
            n_both += 1
            if first is None:
                first = st
    return n_wt0, n_jack, n_both, first

ntrip = 0; nfound = 0
fails4 = []
for c in range(0, MAXN + 1):
    for a in range(0, c + 1):
        b = c - a
        for mu in parts(a):
            for nu in parts(b):
                prod_m = pmul(MJd[mu], MJd[nu])
                prod_j = pmul(JJd[mu], JJd[nu])
                for lam in parts(c):
                    if LR[(mu, nu, lam)] != 1:
                        continue
                    Mv = pform(mac_weight, prod_m, MJd[lam])
                    Jv = pform(jack_weight, prod_j, JJd[lam])
                    n_wt0, n_jack, n_both, first = diagram_search(mu, nu, lam, Jv, Mv)
                    ntrip += 1
                    ok = n_both > 0
                    if ok:
                        nfound += 1
                    else:
                        fails4.append((mu, nu, lam, n_jack))
                    record('4.strong_stanley', ok,
                           "mu=%s nu=%s lam=%s: #wt0=%d #jack-match=%d #jack&mac-match=%d" % (mu, nu, lam, n_wt0, n_jack, n_both))
print("4.strong_stanley range summary:", "stanley_conj_8_5_macdonald_c1_common_diagram_exists: %d/%d triples with c=1 (|lam|<=%d) have a weight-0 diagram matching Jack and Macdonald (%.1fs)" % (nfound, ntrip, MAXN, time.time() - t1))
if fails4:
    print("   failing triples (mu, nu, lam, #diagrams matching Jack only):", fails4)

# ================================================================ summary
print("")
for k in sorted(COUNTS):
    print("  %-20s pass=%d fail=%d" % (k, COUNTS[k][0], COUNTS[k][1]))
print("TOTAL time %.1fs" % (time.time() - T0))
if FAILS:
    print("SUMMARY: FAIL (%d failing cases); first: %s" % (len(FAILS), FAILS[0]))
    sys.exit(1)
print("SUMMARY: ALL PASS")
