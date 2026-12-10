# jack_hook21_pieri.sage
#
# CLAIMS TESTED (Jack case; nu = (2,1^k), |nu| = k+2; g_T = <J_mu J_nu, J_lam>_alpha).
#   (0) Conventions: Sage's SymmetricFunctions(F).jack(t=alpha).P() has parameter alpha:
#       P_(2) = m_2 + 2/(1+alpha) m_11, <P_lam,P_lam> = c'_lam/c_lam, Sage J_lam = c_lam P_lam.
#   (1) Vertical Pieri: P_mu e_r = sum_lam psi'_{lam/mu} P_lam, over lam > mu with lam/mu a
#       vertical r-strip.
#   (2) P_(1^r) = e_r;  P_nu = e_1 e_{k+1} - c_k e_{k+2}, c_k = psi'_{(1^{k+2})/(1^{k+1})}
#       = (k+2) alpha/(k+1+alpha).
#   (3) Double Pieri: g_T = c_mu c_nu c'_lam ( sum_rho psi'_{rho/mu} psi'_{lam/rho}
#       - c_k [lam/mu vertical strip] psi'_{lam/mu} ), rho/mu vertical (k+1)-strip, lam/rho one box.
#   (4) Classification: g_T != 0 only if lam/mu is a vertical strip meeting >= 2 columns, or
#       lam/mu has exactly one row with 2 boxes and every other row <= 1 box.  If lam/mu is a
#       vertical strip in exactly one column, g_T = 0.
#   (5) Two-column vertical strip (columns j0 < j1, column-j1 boxes rows a1..a1+m1-1, column-j0
#       boxes rows a0..a0+m0-1, d = j1-j0, e = a0-(a1+m1)):  g_T = c_mu c_nu c'_lam psi'_{lam/mu} F,
#       F = alpha m0 m1 (alpha d+e)(2alpha+m0+m1-2)(alpha d+e+m0+m1)
#           / [(alpha+m0-1)(alpha+m1-1)(alpha+m0+m1-1)(alpha(d-1)+e+1)(alpha d+alpha+e+m0+m1-1)],
#       and the five denominator factors are U_lam(a0,j0), U_lam(a1,j1), L_nu(0,0),
#       L_mu(a1+m1-1,j0), U_lam(a1,j0).
#   (6) Domino case (stanley/hidden_structure_2/wall_factorization_2.tex, Lemma lem:c1, Jack
#       statement): g_T = [D_T] = prod_{s in mu} (U_mu(s) if switched else L_mu(s))
#       * prod_{s in nu} L_nu(s) * prod_{s in lam} (L_lam(s) if switched else U_lam(s)),
#       switched boxes as in the lemma.  Also tested: the switched boxes are distinct, lie in the
#       shapes, and are as many in lam as in mu (wt(D_T) = 0).
#   (6') Per-row variant (requested by the main session): as (6), but the second kind of switched
#       boxes is, for EVERY row r < r0 meeting lam/mu, the box (r,c0) of lam and the box (r,c0-1)
#       of mu.  Claim g_T = [D'_T].  Reported separately as claim6p.
#
# Conventions (Macdonald, Symmetric Functions 2nd ed., VI.10; Stanley, Adv. Math. 77 (1989)):
#   cell (i,j) = row i, column j from 0 (English); arm a = sigma_i - j - 1, leg l = sigma'_j - i - 1;
#   L = l + 1 + a alpha, U = l + (a+1) alpha; c = prod L, c' = prod U; b_sigma(s) = L/U on sigma, 1 off.
#   psi'_{lam/mu} = prod over cells of lam in columns meeting lam/mu and rows not meeting it of
#   b_lam(s)/b_mu(s).  Jack scalar product <p_rho,p_sigma> = delta z_rho alpha^len(rho), computed
#   here directly from p-expansions (not with Sage's scalar product).
#   The left sides (Sage Jack polynomials, products in the power-sum basis, own scalar product)
#   and the right sides (hook products) are computed independently.
#
# Source: brief from the main session, 2026-12-09 (wall_factorization_2.tex Prop. prop:doublepieri,
#   Lemma lem:c1; Jack specialisation).  Date: 2026-12-09.
# Evidence only: this is a finite check and proves nothing outside the tested range.
#
# Run:  perl -e 'alarm shift; exec @ARGV' 3000 /usr/local/bin/sage jack_hook21_pieri.sage
#       (perl alarm = 3000 s time limit, since coreutils timeout is not installed; exit status 1 if any case fails)
# Env:  HP_MAXMU  largest |mu| for claims 3-6 (default 5);  HP_MAXK largest k (default 3)
#       HP_MAXMU1 largest |mu| for claim 1 (default 5);  HP_MAXR largest r for claim 1 (default 4)
#       HP_PERTURB one of  psi | F | class | domino | ck   (deliberate error, should give FAIL)
# Exact arithmetic only (Q(alpha)).  Deterministic, no random numbers.

import os, sys, time
from collections import Counter

PERTURB = os.environ.get('HP_PERTURB', '')
MAXMU = int(os.environ.get('HP_MAXMU', '5'))
MAXK = int(os.environ.get('HP_MAXK', '3'))
MAXMU1 = int(os.environ.get('HP_MAXMU1', '5'))
MAXR = int(os.environ.get('HP_MAXR', '4'))

R = PolynomialRing(QQ, 'alpha'); alpha = R.gen()
K = R.fraction_field(); alpha = K(alpha)

FAILS = []; NPASS = [0]
T0 = time.time()
def report(label, ok, detail='', quiet=False):
    if ok: NPASS[0] += 1
    else: FAILS.append(label)
    if (not ok) or (not quiet):
        print('%s  %s %s' % ('PASS' if ok else 'FAIL', label, detail)); sys.stdout.flush()

def ps(p): return str(tuple(p)).replace(' ', '')

# ------------------------------------------------------------------ partitions and hooks
def rowLen(s, i): return s[i] if 0 <= i < len(s) else 0
def colLen(s, j): return sum(1 for x in s if x > j)
def cells(s): return [(i, j) for i in range(len(s)) for j in range(s[i])]
def inside(s, c): return c[0] < len(s) and c[1] < s[c[0]]
def arm(s, c): return rowLen(s, c[0]) - c[1] - 1
def leg(s, c): return colLen(s, c[1]) - c[0] - 1
def L(s, c): assert inside(s, c); return leg(s, c) + 1 + arm(s, c) * alpha
def U(s, c): assert inside(s, c); return leg(s, c) + (arm(s, c) + 1) * alpha
def cc(s): return prod([L(s, c) for c in cells(s)], K(1))
def cp(s): return prod([U(s, c) for c in cells(s)], K(1))
def b(s, c):
    if not inside(s, c): return K(1)
    if PERTURB == 'psi': return U(s, c) / L(s, c)        # deliberate error
    return L(s, c) / U(s, c)
def parts(n): return [tuple(p) for p in Partitions(n)]
def contained(mu, lam): return len(mu) <= len(lam) and all(mu[i] <= lam[i] for i in range(len(mu)))
def skew(lam, mu): return [(i, j) for i in range(len(lam)) for j in range(rowLen(mu, i), lam[i])]
def is_vstrip(lam, mu): return contained(mu, lam) and all(lam[i] - rowLen(mu, i) <= 1 for i in range(len(lam)))
def psi_prime(lam, mu):
    assert is_vstrip(lam, mu)
    sk = skew(lam, mu)
    cols = set(c[1] for c in sk); rows = set(c[0] for c in sk)
    return prod([b(lam, s) / b(mu, s) for s in cells(lam) if s[1] in cols and s[0] not in rows], K(1))
def add_vstrips(mu, r):
    """all lam with lam/mu a vertical r-strip (by adding one box to each of r rows)"""
    out = []
    n = len(mu) + r
    m = list(mu) + [0] * r
    from itertools import combinations
    for rows in combinations(range(n), r):
        lam = m[:]
        for i in rows: lam[i] += 1
        if all(lam[i] >= lam[i + 1] for i in range(n - 1)):
            out.append(tuple(x for x in lam if x > 0))
    return out
def nu_of(k): return tuple([2] + [1] * k)

# ------------------------------------------------------------------ Sage Jack, own p-basis arithmetic
Sym = SymmetricFunctions(K)
SP = Sym.jack(t=R.gen()).P(); SJ = Sym.jack(t=R.gen()).J()
Sp = Sym.p(); Se = Sym.e(); Sm = Sym.m()
_P = {}
def Pdict(lam):
    if lam not in _P:
        if len(lam) == 0: _P[lam] = {(): K(1)}
        else: _P[lam] = {tuple(k): K(v) for k, v in Sp(SP[Partition(list(lam))]).monomial_coefficients().items()}
    return _P[lam]
_E = {}
def Edict(r):
    if r not in _E: _E[r] = {tuple(k): K(v) for k, v in Sp(Se[Partition([r])]).monomial_coefficients().items()}
    return _E[r]
def zl(rho):
    z = 1
    for k, m in Counter(rho).items(): z *= k ** m * factorial(m)
    return z * alpha ** len(rho)
def pmul(f, g):
    h = {}
    for r1, c1 in f.items():
        for r2, c2 in g.items():
            r = tuple(sorted(r1 + r2, reverse=True))
            h[r] = h.get(r, K(0)) + c1 * c2
    return {r: c for r, c in h.items() if c != 0}
def padd(f, g, s=1):
    h = dict(f)
    for r, c in g.items(): h[r] = h.get(r, K(0)) + s * c
    return {r: c for r, c in h.items() if c != 0}
def pscale(f, x): return {r: x * c for r, c in f.items() if x * c != 0}
def pair(f, g): return sum((c * g[r] * zl(r) for r, c in f.items() if r in g), K(0))
def Jdict(lam): return pscale(Pdict(lam), cc(lam))

print('# jack_hook21_pieri.sage  MAXMU=%d MAXK=%d MAXMU1=%d MAXR=%d PERTURB=%r' % (MAXMU, MAXK, MAXMU1, MAXR, PERTURB))

# ------------------------------------------------------------------ (0) conventions
t1 = time.time()
P2m = {tuple(k): v for k, v in Sm(SP[Partition([2])]).monomial_coefficients().items()}
report('conv P_(2) = m_2 + 2/(1+alpha) m_11 (Sage parameter is alpha)',
       P2m == {(2,): K(1), (1, 1): 2 / (1 + alpha)}, str(P2m))
bad = []; nn = 0
for n in range(1, max(MAXMU + MAXK + 2, MAXMU1 + MAXR) + 1):
    for lam in parts(n):
        nn += 1
        if pair(Pdict(lam), Pdict(lam)) != cp(lam) / cc(lam): bad.append(('norm', lam))
        Jsage = {tuple(k): K(v) for k, v in Sp(SJ[Partition(list(lam))]).monomial_coefficients().items()}
        if Jsage != Jdict(lam): bad.append(('J', lam))
report('conv <P_lam,P_lam> = c\'/c and Sage J = c P, all |lam| <= %d' % n, not bad, '(%d partitions) bad=%s' % (nn, bad[:3]))
print('# (0) time %.1fs' % (time.time() - t1))

# ------------------------------------------------------------------ (1) vertical Pieri
t1 = time.time(); n1 = 0
for m in range(0, MAXMU1 + 1):
    for mu in parts(m):
        for r in range(1, MAXR + 1):
            lhs = pmul(Pdict(mu), Edict(r))
            rhs = {}
            lams = add_vstrips(mu, r)
            for lam in lams: rhs = padd(rhs, pscale(Pdict(lam), psi_prime(lam, mu)))
            # also: no lam outside the vertical strips has nonzero coefficient (implied by equality)
            ok = (lhs == rhs)
            n1 += 1
            report('claim1 mu=%s r=%d' % (ps(mu), r), ok, '(%d terms lam)' % len(lams))
print('# (1) %d cases, time %.1fs' % (n1, time.time() - t1))

# ------------------------------------------------------------------ (2)
t1 = time.time()
for r in range(1, MAXK + 3):
    report('claim2 P_(1^%d) = e_%d' % (r, r), Pdict(tuple([1] * r)) == Edict(r))
def ck_formula(k):
    if PERTURB == 'ck': return (k + 2) * alpha / (k + 2 + alpha)          # deliberate error
    return (k + 2) * alpha / (k + 1 + alpha)
for k in range(0, max(MAXK, 4) + 1):
    ckpsi = psi_prime(tuple([1] * (k + 2)), tuple([1] * (k + 1)))
    rhs = padd(pmul(Edict(1), Edict(k + 1)), pscale(Edict(k + 2), ck_formula(k)), -1)
    report('claim2 k=%d  P_%s = e_1 e_%d - c_k e_%d, c_k = psi\' = (k+2)a/(k+1+a)' % (k, ps(nu_of(k)), k + 1, k + 2),
           Pdict(nu_of(k)) == rhs and ckpsi == ck_formula(k), 'psi\'=%s' % ckpsi)
print('# (2) time %.1fs' % (time.time() - t1))

# ------------------------------------------------------------------ (3)-(6)
def classify(lam, mu):
    """('notcontained'|'vstrip'|'domino'|'other', number of columns of lam/mu)"""
    if not contained(mu, lam): return 'notcontained', None
    sk = skew(lam, mu); ncol = len(set(c[1] for c in sk))
    d = [lam[i] - rowLen(mu, i) for i in range(len(lam))]
    if all(x <= 1 for x in d): return 'vstrip', ncol
    if sum(1 for x in d if x == 2) == 1 and all(x <= 2 for x in d): return 'domino', ncol
    return 'other', ncol

def F_formula(m0, m1, d, e):
    a = alpha
    third = (2 * a + m0 + m1 - 1) if PERTURB == 'F' else (2 * a + m0 + m1 - 2)   # 'F': deliberate error
    num = a * m0 * m1 * (a * d + e) * third * (a * d + e + m0 + m1)
    den = (a + m0 - 1) * (a + m1 - 1) * (a + m0 + m1 - 1) * (a * (d - 1) + e + 1) * (a * d + a + e + m0 + m1 - 1)
    return num / den

def domino_DT(lam, mu, nu, per_row=False):
    sk = skew(lam, mu)
    dd = [lam[i] - rowLen(mu, i) for i in range(len(lam))]
    r0 = [i for i in range(len(lam)) if dd[i] == 2][0]
    c0 = lam[r0] - 1                          # domino in columns c0-1, c0
    S = [c for c in sk if c[0] != r0]
    rows = set(c[0] for c in sk); cols = set(c[1] for c in sk)
    sw_mu = [s for s in cells(mu) if s[1] in cols and s[0] not in rows]
    sw_lam = [s for s in cells(lam) if s[1] in cols and s[0] not in rows]
    comps = []
    for col in sorted(set(c[1] for c in S)):
        rs = sorted(c[0] for c in S if c[1] == col)
        run = [rs[0]]
        for x in rs[1:]:
            if x == run[-1] + 1: run.append(x)
            else: comps.append((col, run)); run = [x]
        comps.append((col, run))
    if per_row:                               # claim (6'): every row r < r0 meeting lam/mu
        if PERTURB != 'domino':
            for r in sorted(set(c[0] for c in S)):
                if r < r0:
                    sw_lam.append((r, c0)); sw_mu.append((r, c0 - 1))
    elif PERTURB != 'domino':                 # 'domino': deliberately omit the component switches
        for col, run in comps:
            if run[-1] < r0:
                sw_lam.append((run[0], c0)); sw_mu.append((run[-1], c0 - 1))
    in_shapes = all(inside(lam, s) for s in sw_lam) and all(inside(mu, s) for s in sw_mu)
    distinct = len(set(sw_lam)) == len(sw_lam) and len(set(sw_mu)) == len(sw_mu)
    if not in_shapes: return None, False, distinct, False, (r0, c0, comps, sw_mu, sw_lam)
    smu = set(sw_mu); slam = set(sw_lam)
    val = prod([U(mu, s) if s in smu else L(mu, s) for s in cells(mu)], K(1)) * cc(nu) \
        * prod([L(lam, s) if s in slam else U(lam, s) for s in cells(lam)], K(1))
    return val, True, distinct, len(sw_lam) == len(sw_mu), (r0, c0, comps, sw_mu, sw_lam)

t1 = time.time()
stats = Counter()
for k in range(0, MAXK + 1):
    nu = nu_of(k); Jnu = Jdict(nu); cnu = cc(nu); ckv = ck_formula(k)
    for m in range(0, MAXMU + 1):
        tk = time.time()
        cnt = Counter(); first = {}
        def fail(tag, msg):
            cnt[tag + '_fail'] += 1
            if tag not in first: first[tag] = msg
        for mu in parts(m):
            prodJ = pmul(Jdict(mu), Jnu)
            for lam in parts(m + k + 2):
                g = pair(prodJ, Jdict(lam))
                # ---- (3)
                S3 = K(0)
                if contained(mu, lam):
                    for rho in add_vstrips(mu, k + 1):
                        if contained(rho, lam) and sum(lam) - sum(rho) == 1:
                            S3 += psi_prime(rho, mu) * psi_prime(lam, rho)
                    if is_vstrip(lam, mu): S3 -= ckv * psi_prime(lam, mu)
                rhs3 = cc(mu) * cnu * cp(lam) * S3
                cnt['3'] += 1
                if g != rhs3: fail('3', 'mu=%s nu=%s lam=%s g_T=%s rhs=%s' % (ps(mu), ps(nu), ps(lam), g.factor() if g else 0, rhs3.factor() if rhs3 else 0))
                # ---- (4)
                typ, ncol = classify(lam, mu)
                stats[(typ, ncol if typ == 'vstrip' and ncol is not None and ncol <= 2 else ('>=3' if typ == 'vstrip' else None), g != 0)] += 1
                cnt['4'] += 1
                allowed = (typ == 'vstrip' and ncol >= (3 if PERTURB == 'class' else 2)) or typ == 'domino'
                if g != 0 and not allowed: fail('4', 'g_T != 0 but lam/mu is %s (ncol=%s): mu=%s nu=%s lam=%s g_T=%s' % (typ, ncol, ps(mu), ps(nu), ps(lam), g.factor()))
                if typ == 'vstrip' and ncol == 1 and g != 0: fail('4', 'one-column strip with g_T != 0: mu=%s lam=%s g_T=%s' % (ps(mu), ps(lam), g.factor()))
                # ---- (5)
                if typ == 'vstrip' and ncol == 2:
                    cnt['5'] += 1
                    sk = skew(lam, mu)
                    j0, j1 = sorted(set(c[1] for c in sk))
                    r0s = sorted(c[0] for c in sk if c[1] == j0); r1s = sorted(c[0] for c in sk if c[1] == j1)
                    a0, m0, a1, m1 = r0s[0], len(r0s), r1s[0], len(r1s)
                    struct = (r0s == list(range(a0, a0 + m0)) and r1s == list(range(a1, a1 + m1))
                              and a1 + m1 <= a0 and m0 + m1 == k + 2)
                    d = j1 - j0; e = a0 - (a1 + m1)
                    rhs5 = cc(mu) * cnu * cp(lam) * psi_prime(lam, mu) * F_formula(m0, m1, d, e)
                    hooks = [(alpha + m0 - 1, U(lam, (a0, j0))), (alpha + m1 - 1, U(lam, (a1, j1))),
                             (alpha + m0 + m1 - 1, L(nu, (0, 0))), (alpha * (d - 1) + e + 1, L(mu, (a1 + m1 - 1, j0))),
                             (alpha * d + alpha + e + m0 + m1 - 1, U(lam, (a1, j0)))]
                    hooks_ok = all(x == y for x, y in hooks)
                    if not (struct and g == rhs5 and hooks_ok):
                        fail('5', 'mu=%s nu=%s lam=%s (j0,j1,a0,m0,a1,m1,d,e)=%s structure=%s formula=%s hooks=%s g_T=%s rhs=%s' % (
                            ps(mu), ps(nu), ps(lam), (j0, j1, a0, m0, a1, m1, d, e), struct, g == rhs5,
                            [x == y for x, y in hooks], g.factor() if g else 0, rhs5.factor() if rhs5 else 0))
                # ---- (6)
                if typ == 'domino':
                    cnt['6'] += 1
                    val, ins, dist, bal, data = domino_DT(lam, mu, nu)
                    ncomp_above = [len(run) for col, run in data[2] if run[-1] < data[0]]
                    stats[('domino: some component above r0', bool(ncomp_above))] += 1
                    stats[('domino: some component above r0 with >= 2 rows', any(x >= 2 for x in ncomp_above))] += 1
                    if not (ins and dist and bal and g == val):
                        fail('6', 'mu=%s nu=%s lam=%s (r0,c0,components,switched mu,switched lam)=%s in_shapes=%s distinct=%s balanced=%s g_T=%s [D_T]=%s' % (
                            ps(mu), ps(nu), ps(lam), data, ins, dist, bal, g.factor() if g else 0, val.factor() if val else val))
                    # ---- (6')
                    cnt['6p'] += 1
                    val, ins, dist, bal, data = domino_DT(lam, mu, nu, per_row=True)
                    if not (ins and dist and bal and g == val):
                        fail('6p', 'mu=%s nu=%s lam=%s (r0,c0,components,switched mu,switched lam)=%s in_shapes=%s distinct=%s balanced=%s g_T=%s [D\'_T]=%s' % (
                            ps(mu), ps(nu), ps(lam), data, ins, dist, bal, g.factor() if g else 0, val.factor() if val else val))
        for tag in ['3', '4', '5', '6', '6p']:
            if cnt[tag] == 0: continue
            nf = cnt[tag + '_fail']
            report('claim%s k=%d |mu|=%d' % (tag, k, m), nf == 0,
                   '(%d triples tested, %d fail)%s' % (cnt[tag], nf, ('  FIRST FAILURE: ' + first[tag]) if nf else ''))
        print('#   k=%d |mu|=%d time %.1fs' % (k, m, time.time() - tk)); sys.stdout.flush()
print('# (3)-(6) time %.1fs' % (time.time() - t1))
print('# observation (not a claim): counts of (type of lam/mu, number of columns if vertical strip, g_T != 0):')
for key in sorted(stats, key=str): print('#   %s : %d' % (key, stats[key]))

print('# total time %.1fs' % (time.time() - T0))
print('SUMMARY: %s  (%d passing lines, %d failing)  MAXMU=%d MAXK=%d MAXMU1=%d MAXR=%d PERTURB=%r' % (
    'ALL PASS' if not FAILS else 'FAILURES', NPASS[0], len(FAILS), MAXMU, MAXK, MAXMU1, MAXR, PERTURB))
if FAILS: sys.exit(1)
