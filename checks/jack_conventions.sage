# jack_conventions.sage
#
# CLAIM TESTED.  The Lean definitions in lean/stanley/StanleyConj/{Partition,SymFun,Schur,Jack,
# StanleyDiagram,Conjectures}.lean, transcribed literally below, mean what they are meant to mean:
#   (1) IsJackP (homogeneous of degree |lam|, [x^lam] = 1 in N=|lam| variables, [x^mu] = 0 unless
#       mu dominated by lam, <P_lam,P_mu>_alpha = 0 for lam != mu) has a unique solution over Q(a),
#       found here by solving the linear conditions in the power-sum basis; all pairs are orthogonal.
#   (2) that solution equals Sage's built-in Jack P (parameter t = alpha = a).
#   (3) [p_1^n] J_lam = 1, J_lam = c_lam P_lam, c_lam = prod of lower hooks l+1+a*alpha.
#   (4) schur (Newton h_n + Jacobi-Trudi) equals Sage's Schur function, and lrCoeff (Hall product)
#       equals the LR coefficient of Sage.
#   (5) jackPair(mu,nu,lam) = <J_mu J_nu, J_lam>_alpha lies in Z_{>=0}[alpha] when |mu|+|nu|=|lam|.
#   (6) stanley1989_conj_8_5_c1_hook_product: whenever lrCoeff = 1 there is a state U/L per cell
#       of mu, nu, lam, with exactly |lam| U's and |lam| L's, such that jackPair = product of
#       hooks of the chosen states (no flip on lam).
#   (7) Hanlon: <J_211 J_211, J_22211>_alpha = 384 a^5 (1+a)^3 (4+a)(5+a).
#
# Conventions (all copied from the Lean files): cell (i,j) = row i, column j, from 0;
# arm = rowLen(i)-j-1, leg = colLen(j)-i-1; upper = leg + (arm+1)*a, lower = leg + 1 + arm*a;
# Jack form <p_rho,p_sigma> = delta z_rho a^len(rho); Hall form: a = 1 weight, z_rho only.
#
# Source: stanley/lean/stanley/StanleyConj (Stanley, Conjectures 8.3 and 8.5 of the 1989 Adv.Math.
# paper "Some combinatorial properties of Jack symmetric functions").
# Date: 2026-12-05.   Evidence only; this is a finite check and proves nothing.
#
# Run:  /usr/local/bin/sage jack_conventions.sage      (exit status 1 if any case fails)
# Env:  JACK_MAXN   largest |lam| for checks 1-3,5,6 (default 8; up to 10 allowed)
#       JACK_PERTURB one of  swap_arm_leg | c_upper | count_off | flip_lam | stanley_swap   (deliberate error)
# Exact arithmetic only (QQ, QQ[a], Q(a)).  Deterministic, no random numbers.

import os, sys, time
from math import factorial

PERTURB = os.environ.get('JACK_PERTURB', '')
MAXN = int(os.environ.get('JACK_MAXN', '8'))
MLR = 6          # largest size for the LR / Schur checks (check 4)
M = max(8, MAXN)  # power sums p_1..p_M are the generators of the ambient ring
assert MAXN <= 10

R = PolynomialRing(QQ, 'a'); a = R.gen()
K = R.fraction_field()
S = PolynomialRing(QQ, ['a'] + ['p%d' % k for k in range(1, M + 1)], order='degrevlex')
aS = S.gen(0)
pS = [None] + [S.gen(k) for k in range(1, M + 1)]

FAILS = []
T0 = time.time()
def report(label, ok, detail=''):
    print('%s  %s %s' % ('PASS' if ok else 'FAIL', label, detail))
    sys.stdout.flush()
    if not ok:
        FAILS.append(label)

# ---------------------------------------------------------------- Partition.lean
def rowLen(mu, i): return mu[i] if i < len(mu) else 0
def colLen(mu, j): return sum(1 for x in mu if x > j)
def cells(mu): return [(i, j) for i in range(len(mu)) for j in range(mu[i])]
def sub(x, y): return max(x - y, 0)                    # natural subtraction as in Lean
def arm_raw(mu, c): return sub(sub(rowLen(mu, c[0]), c[1]), 1)
def leg_raw(mu, c): return sub(sub(colLen(mu, c[1]), c[0]), 1)
def arm(mu, c): return leg_raw(mu, c) if PERTURB == 'swap_arm_leg' else arm_raw(mu, c)
def leg(mu, c): return arm_raw(mu, c) if PERTURB == 'swap_arm_leg' else leg_raw(mu, c)
def domle(mu, lam):
    if sum(mu) != sum(lam): return False
    L = max(len(mu), len(lam)) + 1
    return all(sum(rowLen(mu, i) for i in range(k)) <= sum(rowLen(lam, i) for i in range(k))
               for k in range(L + 1))
def parts(n):          # partitions of n, lexicographically ascending (a linear extension of dominance)
    return [tuple(p) for p in Partitions(n)][::-1]

# ---------------------------------------------------------------- SymFun.lean
def ex(rho):                                  # multiplicity form (e_1..e_M)
    e = [0] * M
    for r in rho: e[r - 1] += 1
    return tuple(e)
def zee_e(e):
    z = 1
    for k, m in enumerate(e, 1): z *= k ** m * factorial(m)
    return z
def len_e(e): return sum(e)
def rho_of(e): return tuple(sum(([k] * m for k, m in reversed(list(enumerate(e, 1)))), []))
def mon_e(e):
    m = S(1)
    for k, mm in enumerate(e, 1): m *= pS[k] ** mm
    return m

def topoly(rho, N):
    """coefficients of toPoly N p_rho: dict exponent vector (length N) -> int"""
    cur = {tuple([0] * N): 1}
    for r in rho:
        nxt = {}
        for v, c in cur.items():
            for i in range(N):
                w = list(v); w[i] += r; w = tuple(w)
                nxt[w] = nxt.get(w, 0) + c
        cur = nxt
    return cur
_topoly_cache = {}
def monCoeff_rho(N, mu, rho):
    key = (N, rho)
    if key not in _topoly_cache: _topoly_cache[key] = topoly(rho, N)
    return _topoly_cache[key].get(tuple(rowLen(mu, i) for i in range(N)), 0)

def split(f):
    """S polynomial -> dict e-tuple -> element of R=Q[a] (coefficient of the power-sum monomial)"""
    d = {}
    for k, c in f.dict().items():
        k = tuple(k)
        d[k[1:]] = d.get(k[1:], R(0)) + c * a ** k[0]
    return {e: c for e, c in d.items() if c != 0}
def diagForm(w, f, g):          # f,g dicts (support = f.support as in Lean)
    return sum((f[e] * g[e] * w(e) for e in f if e in g), R(0))
def hallW(e): return R(zee_e(e))
def jackW(e): return R(zee_e(e)) * a ** len_e(e)

# ---------------------------------------------------------------- Schur.lean
_h = {0: S(1)}
def hFun(n):
    if n not in _h:
        m = n - 1       # n = m+1
        _h[n] = (QQ(1) / n) * sum((pS[r + 1] * hFun(m - r) for r in range(m + 1)), S(0))
    return _h[n]
def hInt(k): return S(0) if k < 0 else hFun(k)
def det_dp(Mx, n):
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def f(i, used):
        if i == n: return S(1)
        tot = S(0)
        for j in range(n):
            if used >> j & 1 or Mx[i][j] == 0: continue
            sgn = (-1) ** bin(used >> (j + 1)).count('1')      # number of used columns right of j
            tot += sgn * Mx[i][j] * f(i + 1, used | (1 << j))
        return tot
    return f(0, 0)
_schur = {}
def schur(lam):
    if lam not in _schur:
        n = len(lam)
        Mx = [[hInt(rowLen(lam, i) - i + j) for j in range(n)] for i in range(n)]
        _schur[lam] = det_dp(Mx, n) if n > 0 else S(1)
    return _schur[lam]

# ---------------------------------------------------------------- Jack.lean
def upper(lam, c): return leg(lam, c) + (arm(lam, c) + 1) * a
def lower(lam, c): return leg(lam, c) + 1 + arm(lam, c) * a
def lower_c(lam, c): return leg_raw(lam, c) + 1 + arm_raw(lam, c) * a if PERTURB == 'stanley_swap' else lower(lam, c)
def stanley_hooks(sh, c):                       # hooks used in check 6 / 7
    if PERTURB == 'stanley_swap':               # wrong: arm and leg swapped in the Stanley hooks only
        return arm_raw(sh, c) + (leg_raw(sh, c) + 1) * a, arm_raw(sh, c) + 1 + leg_raw(sh, c) * a
    return upper(sh, c), lower(sh, c)
def jackC(lam):
    h = upper if PERTURB == 'c_upper' else lower_c
    r = R(1)
    for c in cells(lam): r *= h(lam, c)
    return r

# ---------------------------------------------------------------- check 1: P_lam from the conditions
P = {}          # lam -> dict e -> K
def solve_P(lam):
    n = sum(lam)
    rhos = parts(n)
    cols = [ex(r) for r in rhos]
    rows, rhs = [], []
    # monic
    rows.append([K(monCoeff_rho(n, lam, r)) for r in rhos]); rhs.append(K(1))
    for mu in parts(n):
        if mu == lam: continue
        if not domle(mu, lam):                      # triangular: coefficient 0
            rows.append([K(monCoeff_rho(n, mu, r)) for r in rhos]); rhs.append(K(0))
        else:                                        # mu strictly dominated: orthogonality
            Pm = P[mu]
            rows.append([Pm.get(ex(r), K(0)) * jackW(ex(r)) for r in rhos]); rhs.append(K(0))
    A = matrix(K, rows); b = vector(K, rhs)
    rk = A.rank()
    sol = A.solve_right(b)
    return {cols[i]: sol[i] for i in range(len(rhos)) if sol[i] != 0}, (rk == len(rhos)), A.nrows(), len(rhos)

def down_closure(targets, n):
    return [mu for mu in parts(n) if any(domle(mu, t) for t in targets)]

def monCoeff_P(lam_n, mu, Pd):                     # [x^mu] in N variables of the p-expansion Pd
    return sum((c * monCoeff_rho(lam_n, mu, rho_of(e)) for e, c in Pd.items()), K(0))

print('# jack_conventions.sage  MAXN=%d PERTURB=%r' % (MAXN, PERTURB))
print('# --- check 1/2/3: P_lam by solving the defining conditions (p-basis, evaluation to N=|lam| variables)')
Sym = SymmetricFunctions(K); SJ = Sym.jack(t=a).P(); Sp = Sym.p()
t1 = time.time()
HANLON_T = [(2, 2, 2, 1, 1)]
for n in range(0, MAXN + 1):
    plist = parts(n)
    for lam in plist:
        Pd, unique, nr, nc = solve_P(lam)
        P[lam] = Pd
        # re-evaluate the Lean conditions on the solution, independently of the system matrix
        okmon = (monCoeff_P(n, lam, Pd) == 1)
        oktri = all(domle(mu, lam) or monCoeff_P(n, mu, Pd) == 0 for mu in plist)
        # Sage comparison
        sg = {tuple(k): v for k, v in Sp(SJ[Partition(list(lam))]).monomial_coefficients().items()} if n > 0 else {(): K(1)}
        mine = {rho_of(e): c for e, c in Pd.items()}
        oksage = (sg == mine)
        # normalisation [p_1^n] J = 1
        J1 = jackC(lam) * Pd.get(ex(tuple([1] * n)), K(0))
        ok3 = (J1 == 1)
        report('check1 P_%s  n=%d' % (str(lam).replace(' ', ''), n),
               unique and nr == nc and okmon and oktri,
               'square system %dx%d full rank=%s monic=%s triangular=%s' % (nr, nc, unique, okmon, oktri))
        report('check2 P_%s == Sage jack(t=a).P' % str(lam).replace(' ', ''), oksage)
        report('check3 [p_1^%d] J_%s = 1' % (n, str(lam).replace(' ', '')), ok3, '(value %s)' % J1)
    # all pairs orthogonal, including incomparable pairs
    npairs, bad = 0, []
    for l1 in plist:
        for l2 in plist:
            if l1 == l2: continue
            npairs += 1
            if diagForm(jackW, P[l1], P[l2]) != 0: bad.append((l1, l2))
    report('check1 all ordered pairs lam!=mu orthogonal, n=%d' % n, not bad,
           '%d ordered pairs, %d incomparable in dominance, bad=%s' %
           (npairs, sum(1 for l1 in plist for l2 in plist if not domle(l1, l2) and not domle(l2, l1)), bad[:3]))
# different sizes: orthogonal automatically (disjoint supports); test sizes <= 4
bad = [(l1, l2) for n1 in range(5) for n2 in range(5) if n1 != n2 for l1 in parts(n1) for l2 in parts(n2)
       if diagForm(jackW, P[l1], P[l2]) != 0]
report('check1 pairs of different sizes (<=4) orthogonal', not bad)
print('# checks 1-3 time %.1fs' % (time.time() - t1))

# size-8 members needed for Hanlon (only the partitions dominated by 22211)
t1 = time.time()
need8 = down_closure(HANLON_T, 8)
if MAXN < 8:
    for lam in need8:
        Pd, unique, nr, nc = solve_P(lam)
        P[lam] = Pd
        sg = {tuple(k): v for k, v in Sp(SJ[Partition(list(lam))]).monomial_coefficients().items()}
        mine = {rho_of(e): c for e, c in Pd.items()}
        report('check1/2 P_%s  n=8 (needed for check 7)' % str(lam).replace(' ', ''),
               unique and sg == mine and jackC(lam) * Pd.get(ex(tuple([1] * 8)), K(0)) == 1,
               'full rank=%s, equals Sage=%s, [p_1^8]J=1' % (unique, sg == mine))
    bad = [(l1, l2) for l1 in need8 for l2 in need8 if l1 != l2 and diagForm(jackW, P[l1], P[l2]) != 0]
    report('check1 pairs among the %d size-8 partitions dominated by 22211 orthogonal' % len(need8), not bad)
print('# size-8 time %.1fs' % (time.time() - t1))

# ---------------------------------------------------------------- J_lam in S, products, pairing
Jpoly = {}; Jdict = {}
def get_J(lam):
    if lam not in Jdict:
        c = jackC(lam)
        d = {}
        for e, x in P[lam].items():
            y = c * x
            if y.denominator() != 1:
                report('check5 J_%s has coefficient not in Q[a] (e=%s)' % (str(lam).replace(' ', ''), e), False)
                print('SUMMARY: FAILURES  (%d failing cases)  MAXN=%d PERTURB=%r  (aborted: J not integral)' % (len(FAILS), MAXN, PERTURB))
                sys.exit(1)
            d[e] = y.numerator()
        Jdict[lam] = d
        poly = S(0)
        for e, y in d.items():
            poly += sum(cf * aS ** i for i, cf in enumerate(y.list())) * mon_e(e)
        Jpoly[lam] = poly
    return Jdict[lam], Jpoly[lam]
def jackPair(mu, nu, lam):
    prod_ = get_J(mu)[1] * get_J(nu)[1]
    return diagForm(jackW, split(prod_), get_J(lam)[0])

# ---------------------------------------------------------------- check 4: Schur and LR
print('# --- check 4: schur and lrCoeff against Sage')
t1 = time.time()
Ssch = SymmetricFunctions(QQ).schur(); Sp0 = SymmetricFunctions(QQ).p()
for n in range(0, MLR + 1):
    bad = []
    for lam in parts(n):
        sg = {tuple(k): v for k, v in Sp0(Ssch[Partition(list(lam))]).monomial_coefficients().items()} if n > 0 else {(): QQ(1)}
        mine = {rho_of(e): c for e, c in split(schur(lam)).items()}
        mine = {k: v(0) if v.degree() <= 0 else None for k, v in mine.items()}
        if sg != mine: bad.append(lam)
    report('check4 schur == Sage, n=%d' % n, not bad, '%d partitions, bad=%s' % (len(parts(n)), bad))
ntri, bad = 0, []
for n1 in range(MLR + 1):
    for n2 in range(MLR + 1):
        if n1 + n2 > M: continue
        for mu in parts(n1):
            for nu in parts(n2):
                spl = split(schur(mu) * schur(nu))
                sg_prod = Ssch[Partition(list(mu))] * Ssch[Partition(list(nu))] if (n1 and n2) else None
                for n3 in range(MLR + 1):
                    for lam in parts(n3):
                        ntri += 1
                        v = diagForm(hallW, spl, split(schur(lam)))
                        assert v.degree() <= 0
                        v = v(0)
                        if n1 + n2 == n3:
                            ref = (Ssch[Partition(list(mu))] * Ssch[Partition(list(nu))]).coefficient(Partition(list(lam))) \
                                  if (n1 and n2) else (1 if (mu == lam if n1 else nu == lam) else 0)
                        else: ref = 0
                        if v != ref: bad.append((mu, nu, lam, v, ref))
report('check4 lrCoeff == Sage LR coeff, all |mu|,|nu|,|lam|<=%d, |mu|+|nu|<=%d' % (MLR, M), not bad,
       '%d triples tested (mismatched sizes included, expected 0), bad=%s' % (ntri, bad[:3]))
print('# check 4 time %.1fs' % (time.time() - t1))

# ---------------------------------------------------------------- check 5, 6, 7
def stanley_choice(mu, nu, lam, T):
    """DP over cells: a choice U/L per cell (no flip on lam), exactly |lam| U and |lam| L, product == T."""
    cl = [(mu, c) for c in cells(mu)] + [(nu, c) for c in cells(nu)] + [(lam, c) for c in cells(lam)]
    nU = sum(lam) + (1 if PERTURB == 'count_off' else 0)
    total = len(cl)
    states = {(0, R(1)): ''}
    for idx, (sh, c) in enumerate(cl):
        u, l = stanley_hooks(sh, c)
        isl = (idx >= len(cl) - sum(lam))
        if PERTURB == 'flip_lam' and isl: u, l = l, u       # wrong: flip on lam
        nxt = {}
        for (k, pr), w in states.items():
            for kk, h, ch in ((k + 1, u, 'U'), (k, l, 'L')):
                q = pr * h
                if kk > nU or (idx + 1 - kk) > total - nU: continue
                if not q.divides(T): continue
                key = (kk, q)
                if key not in nxt: nxt[key] = w + ch
        states = nxt
        if not states: return None
    return states.get((nU, T))

print('# --- check 5/6: all triples with |mu|+|nu|=|lam|=n')
Z = {}
def lr(mu, nu, lam):
    key = (mu, nu)
    if key not in Z: Z[key] = split(schur(mu) * schur(nu))
    return diagForm(hallW, Z[key], split(schur(lam)))(0)
_schur_split = {}
for n in range(0, MAXN + 1):
    t1 = time.time()
    tri = 0; nonneg_bad = []; c1 = 0; lr_nonzero = 0; found = 0; fail6 = []; maxlr = 0
    for n1 in range(n + 1):
        for mu in parts(n1):
            for nu in parts(n - n1):
                for lam in parts(n):
                    tri += 1
                    T = jackPair(mu, nu, lam)
                    coefs = T.list()
                    if not (T == 0 or all(c in ZZ and c >= 0 for c in coefs)):
                        nonneg_bad.append((mu, nu, lam, T))
                    c = lr(mu, nu, lam)
                    maxlr = max(maxlr, c)
                    if c != 0: lr_nonzero += 1
                    if c == 1:
                        c1 += 1
                        w = stanley_choice(mu, nu, lam, T) if T != 0 else None
                        if w is not None: found += 1
                        else: fail6.append((mu, nu, lam, T))
    report('check5 n=%d jackPair in Z>=0[a]' % n, not nonneg_bad,
           '%d triples, bad=%s' % (tri, nonneg_bad[:2]))
    report('check6 n=%d stanley1989_conj_8_5_c1_hook_product choice exists' % n, not fail6,
           '%d triples, c=1 for %d (c!=0 for %d, max c=%s), choice found for %d, failures=%d' %
           (tri, c1, lr_nonzero, maxlr, found, len(fail6)))
    for f in fail6[:5]:
        print('   FAILING TRIPLE mu=%s nu=%s lam=%s  jackPair=%s' % f)
    print('# n=%d time %.1fs' % (n, time.time() - t1))

# mismatched sizes give 0 (support argument), tested for sizes <= 4
bad = [(m1, n1_) for a1 in range(5) for a2 in range(5) for a3 in range(5) if a1 + a2 != a3
       for m1 in parts(a1) for n1_ in parts(a2) for l3 in parts(a3)
       if a3 in range(MAXN + 1) and a1 in range(MAXN + 1) and a2 in range(MAXN + 1)
       and diagForm(jackW, split(get_J(m1)[1] * get_J(n1_)[1]), get_J(l3)[0]) != 0]
report('check5 jackPair = 0 when |mu|+|nu| != |lam| (sizes <= 4)', not bad)

# negative control for the predicate used in check 5
_T = jackPair((1,), (1,), (2,))
report('check5 self-test: predicate rejects (1-a)*T', not all(c in ZZ and c >= 0 for c in ((1 - a) * _T).list()) and all(c in ZZ and c >= 0 for c in _T.list()), '(T = %s)' % _T)
print('# --- check 7: Hanlon')
t1 = time.time()
mu7, nu7, lam7 = (2, 1, 1), (2, 1, 1), (2, 2, 2, 1, 1)
T7 = jackPair(mu7, nu7, lam7)
target = 384 * a ** 5 * (1 + a) ** 3 * (4 + a) * (5 + a)
report('check7 <J_211 J_211, J_22211> = 384 a^5 (1+a)^3 (4+a)(5+a)', T7 == target,
       'computed %s ; factored %s ; lrCoeff=%s' % (T7, T7.factor(), lr(mu7, nu7, lam7)))
w7 = stanley_choice(mu7, nu7, lam7, T7)
report('check7 stanley1989_conj_8_5_c1_hook_product choice exists for (211,211;22211)',
       w7 is not None,
       'witness (cells of mu, nu, lam in row order) %s' % w7)
print('# check 7 time %.1fs' % (time.time() - t1))

print('# total time %.1fs' % (time.time() - T0))
print('SUMMARY: %s  (%d failing cases)  MAXN=%d PERTURB=%r' % ('ALL PASS' if not FAILS else 'FAILURES', len(FAILS), MAXN, PERTURB))
if FAILS: sys.exit(1)
