# maximal_filling.sage
#
# Date: 2026-12-05.
# Run:  cd <this directory> && timeout 3000 /usr/local/bin/sage maximal_filling.sage
#       MAXN=7 timeout 3000 sage maximal_filling.sage              (smaller range)
#       PERTURB=<name> sage maximal_filling.sage                   (self-test, must FAIL)
#           PERTURB in {r_lt, mu_flip, nu_L, lam_noflip}   (each must FAIL)
#           PERTURB=c_pos_drop (drop the clause 0 < c_j) PASSES: for a lam-cell with c_j = 0 and r_i = 0 the
#           cell lies in mu with the same hooks in mu and lam, and swapping its state in both leaves the
#           value unchanged.  So that clause does not affect the value on this range; it is not a self-test.
#
# CLAIM TESTED.  Transcription of ../StanleyConj/MaximalFilling.lean (Stanley 1989, Prop. 8.6, in the
# form of Mickler arXiv:2401.01582 v3 Thm 1.11, and its Macdonald version).  For partitions
# mu, nu, lam with c^lam_{mu nu} = 1 (Schur LR coefficient) and IsMaximalFilling(mu,nu,lam):
#     <J_mu J_nu, J_lam>_{q,t} = [D](Macdonald hooks)
#         (macdonald_maximal_filling_diagram_formula, Check 2)
#     <J_mu J_nu, J_lam>_alpha = [D](Jack hooks)
#         (mickler_2401_01582v3_thm_1_11_maximal_filling_jack, Check 3)
# with D = maxFillDiagram(mu,nu,lam).  Conventions, all as in the Lean files:
#   * cell (i,j): row i, column j, from 0.  arm = rowLen(i)-j-1, leg = colLen(j)-i-1 (natural-number
#     subtraction, as in Lean, but never truncating for a cell of the partition).
#   * c_j = colDiff = colLen_lam(j) - colLen_mu(j)  (Lean: natural subtraction).
#   * r_i = rowMax = (if rowLen_mu(i) < rowLen_lam(i) then i + 1 - colLen_mu(rowLen_lam(i) - 1) else 0)
#     (Lean: natural subtraction; the script counts any case where it would truncate).
#   * IsMaximalFilling: for every k >= 0, rowLen_nu(k) = #{ j < rowLen_lam(0) : k < c_j }.
#   * maxFillState(lam,mu,(i,j)) = U iff 0 < c_j and r_i <= c_j, else L.
#   * D on mu: cell (i,j) has the state of the lam-cell (i + c_j, j); D on nu: all U; D on lam: maxFillState.
#   * value(h, D) = prod_{c in mu} h(D(c), mu, c) * prod_{c in nu} h(D(c), nu, c)
#                   * prod_{c in lam} h(flip D(c), lam, c).
#   * weight(D) = #L(mu) + #L(nu) - #L(lam).
#   * Macdonald hooks: U = 1 - q^(a+1) t^l, L = 1 - q^a t^(l+1).  Jack hooks: U = l + (a+1) alpha,
#     L = l + 1 + a alpha.
#   * macPair = <macJ(mu) macJ(nu), macJ(lam)>_{q,t},  <p_rho,p_rho>_{q,t} = z_rho prod (1-q^r)/(1-t^r),
#     macJ = c_lam P_lam, c_lam = prod_cells (1 - q^a t^(l+1)).
#     jackPair = <jackJ(mu) jackJ(nu), jackJ(lam)>_alpha,  <p_rho,p_rho>_alpha = z_rho alpha^l(rho),
#     jackJ = prod_cells (l + 1 + a alpha) P_lam.
#
# INDEPENDENCE OF THE TWO SIDES.  The left side is computed in the power-sum basis from J_lam obtained
# from Sage's macdonald(q,t).J() / jack(t=alpha).J() and the diagonal scalar product of the Lean files.
# The right side is a product of hooks of the partitions.  Before use, the Sage J families are verified
# (Check 1) to satisfy the Lean characterization IsOrthoTriangular for every size <= MAXN (coefficient
# of m_lam equals c_lam, coefficient of m_mu is 0 for mu not <= lam in dominance order, orthogonality
# for ALL pairs lam != mu of the same size); this characterizes the family uniquely (Lean
# SymFun.macdonald1995_vi_eq_4_7_uniqueness, and the full-rank check in macdonald_conventions.sage).
# Schur LR coefficients come from Sage's Schur basis product (macdonald_conventions.sage, check 0,
# validated the Lean definition of lrCoeff against it for |lam| <= 6).
#
# CHECKS.
#   1. Sage J families satisfy the Lean characterization (sizes <= MAXN).
#   2. all triples with c=1 and IsMaximalFilling, |lam| = |mu|+|nu| <= MAXN: Macdonald pairing == [D].
#   3. same triples: Jack pairing == [D] with Jack hooks.
#   4. same triples: weight(D) = 0.
#   5. for every Macdonald failure: search of ALL weight-0 diagrams for one matching both pairings.
#   6. docstring claims: for c=1, IsMaximalFilling <=> T0(i,j) = i+1-mu'_{j+1} is an LR tableau of weight nu;
#      and then c_j, r_i are the column and row maxima of T0.
#
# A finite check is evidence, not a proof.  Exit status is nonzero if any case fails.

import os, sys, time, itertools
from sage.all import *

MAXN = int(os.environ.get('MAXN', '9'))
PERTURB = os.environ.get('PERTURB', 'none')
print("MAXN =", MAXN, " PERTURB =", PERTURB, " (no randomness used)")
T0 = time.time()
FAILS = []
COUNTS = {}
VERBOSE_PASS = os.environ.get('VERBOSE', '0') == '1'

def record(check, ok, msg, quiet=False):
    COUNTS.setdefault(check, [0, 0])
    COUNTS[check][0 if ok else 1] += 1
    if (not ok) or VERBOSE_PASS or not quiet:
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
    return sorted([tuple(p) for p in Partitions(n)])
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
def domle(mu, lam):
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
def natsub(a, b):
    return a - b if a >= b else 0

# ---------------------------------------------------------------- hooks (Macdonald.lean, Jack.lean)
def macUpper(lam, c):
    return 1 - Rq**(arm(lam, c) + 1) * Rt**leg(lam, c)
def macLower(lam, c):
    return 1 - Rq**arm(lam, c) * Rt**(leg(lam, c) + 1)
def jackUpper(lam, c):
    return Ra1(leg(lam, c)) + (arm(lam, c) + 1) * Ra1.gen()
def jackLower(lam, c):
    return Ra1(leg(lam, c) + 1) + arm(lam, c) * Ra1.gen()
def macC(lam):
    r = Rqt(1)
    for c in cells(lam):
        r *= macLower(lam, c)
    return r
def jackC(lam):
    r = Ra1(1)
    for c in cells(lam):
        r *= jackLower(lam, c)
    return r
# state 0 = U, 1 = L
def macHook(s, lam, c):
    return macUpper(lam, c) if s == 0 else macLower(lam, c)
def jackHook(s, lam, c):
    return jackUpper(lam, c) if s == 0 else jackLower(lam, c)

# ---------------------------------------------------------------- MaximalFilling.lean
def colDiff(lam, mu, j):
    return natsub(collen(lam, j), collen(mu, j))
TRUNC = [0]
def rowMax(lam, mu, i):
    if rowlen(mu, i) < rowlen(lam, i):
        raw = i + 1 - collen(mu, rowlen(lam, i) - 1)
        if raw < 0:
            TRUNC[0] += 1
        return natsub(i + 1, collen(mu, rowlen(lam, i) - 1))
    return 0
def isMaximalFilling(mu, nu, lam):
    w = rowlen(lam, 0)
    for k in range(0, sum(lam) + 2):
        cnt = sum(1 for j in range(w) if k < colDiff(lam, mu, j))
        if rowlen(nu, k) != cnt:
            return False
    return True
def maxFillState(lam, mu, c):
    i, j = c
    cj = colDiff(lam, mu, j)
    if PERTURB == 'r_lt':
        ok = (0 < cj and rowMax(lam, mu, i) < cj)
    elif PERTURB == 'c_pos_drop':
        ok = (rowMax(lam, mu, i) <= cj)
    else:
        ok = (0 < cj and rowMax(lam, mu, i) <= cj)
    return 0 if ok else 1
def maxFillDiagram(mu, nu, lam):
    """returns (state dict on mu cells, on nu cells, on lam cells)"""
    Dm = {}
    for c in cells(mu):
        s = maxFillState(lam, mu, (c[0] + colDiff(lam, mu, c[1]), c[1]))
        if PERTURB == 'mu_flip':
            s = 1 - s
        Dm[c] = s
    Dn = {c: (1 if PERTURB == 'nu_L' else 0) for c in cells(nu)}
    Dl = {c: maxFillState(lam, mu, c) for c in cells(lam)}
    return Dm, Dn, Dl
def weight(D):
    Dm, Dn, Dl = D
    return sum(Dm.values()) + sum(Dn.values()) - sum(Dl.values())
def value(hook, one, mu, nu, lam, D):
    Dm, Dn, Dl = D
    r = one
    for c in cells(mu):
        r *= hook(Dm[c], mu, c)
    for c in cells(nu):
        r *= hook(Dn[c], nu, c)
    for c in cells(lam):
        s = Dl[c] if PERTURB == 'lam_noflip' else 1 - Dl[c]
        r *= hook(s, lam, c)
    return r
def show_diagram(mu, nu, lam, D):
    Dm, Dn, Dl = D
    def rows(sh, Dx):
        return [''.join('UL'[Dx[(i, j)]] for j in range(sh[i])) for i in range(len(sh))]
    return "mu:%s nu:%s lam:%s" % (rows(mu, Dm), rows(nu, Dn), rows(lam, Dl))

# ---------------------------------------------------------------- symmetric functions as p-dicts
def pmul(A, B):
    out = {}
    for r1, c1 in A.items():
        for r2, c2 in B.items():
            r = tuple(sorted(r1 + r2, reverse=True))
            out[r] = out.get(r, 0) + c1 * c2
    return out
def pform(w, A, B):
    return sum((c * B.get(r, 0) * w(r) for r, c in A.items() if r in B), 0)
def mac_weight(rho):
    r = K(zee(rho))
    for k in rho:
        r *= (1 - q**k) / (1 - t**k)
    return r
def jack_weight(rho):
    return Ka(zee(rho)) * al**len(rho)

# ---------------------------------------------------------------- Sage J families
SymK = SymmetricFunctions(K); pK = SymK.p(); mK = SymK.m()
MacJ = SymK.macdonald(q=q, t=t).J()
SymA = SymmetricFunctions(Ka); pA = SymA.p(); mA = SymA.m()
JackJ = SymA.jack(t=al).J()
def sage_pdict(x, pb):
    return {tuple(k): v for k, v in pb(x).monomial_coefficients().items()}

t1 = time.time()
MJ = {(): {(): K(1)}}
JJ = {(): {(): Ka(1)}}
for n in range(1, MAXN + 1):
    for lam in parts(n):
        MJ[lam] = sage_pdict(MacJ(list(lam)), pK)
        JJ[lam] = sage_pdict(JackJ(list(lam)), pA)
    print("   J families computed for size %d (%.1fs)" % (n, time.time() - t1)); sys.stdout.flush()

# ================================================================ CHECK 1
for n in range(1, MAXN + 1):
    P = parts(n)
    badM = []; badJ = []
    for lam in P:
        # monic form: coefficient of m_lam in J_lam is c_lam, coefficient of m_mu zero for mu not <= lam
        for (fam, mb, pb, cfun, Fld, w, bad) in ((MJ, mK, pK, macC, K, mac_weight, badM), (JJ, mA, pA, jackC, Ka, jack_weight, badJ)):
            elt = sum((c * pb(list(r)) for r, c in fam[lam].items()), pb.zero())
            mon = mb(elt)
            md = {tuple(k): v for k, v in mon.monomial_coefficients().items()}
            if md.get(lam, 0) != Fld(cfun(lam)):
                bad.append(('monic', lam))
            for mu, v in md.items():
                if v != 0 and not domle(mu, lam):
                    bad.append(('triangular', lam, mu))
            for mu in P:
                if mu != lam and pform(w, fam[lam], fam[mu]) != 0:
                    bad.append(('orthogonal', lam, mu))
    record('1.mac_J_lean_conditions', not badM, "n=%d: %d partitions, violations=%s" % (n, len(P), badM[:3]))
    record('1.jack_J_lean_conditions', not badJ, "n=%d: %d partitions, violations=%s" % (n, len(P), badJ[:3]))
print("check 1 time %.1fs" % (time.time() - t1)); sys.stdout.flush()

# ================================================================ enumeration
t1 = time.time()
Sym = SymmetricFunctions(QQ); s_sage = Sym.s()
triples = []                      # all (mu,nu,lam) with c=1
n_c1 = {}; n_mf = {}; n_c1_notmf = {}; n_mf_nontriv = {}
notmf_list = []
for a in range(0, MAXN + 1):
    for b in range(0, MAXN + 1 - a):
        for mu in parts(a):
            for nu in parts(b):
                prod = s_sage(list(mu)) * s_sage(list(nu))
                for lam_, cf in prod.monomial_coefficients().items():
                    lam = tuple(lam_)
                    n = a + b
                    if cf != 1:
                        continue
                    n_c1[n] = n_c1.get(n, 0) + 1
                    if isMaximalFilling(mu, nu, lam):
                        n_mf[n] = n_mf.get(n, 0) + 1
                        if a > 0 and b > 0:
                            n_mf_nontriv[n] = n_mf_nontriv.get(n, 0) + 1
                        triples.append((mu, nu, lam))
                    else:
                        n_c1_notmf[n] = n_c1_notmf.get(n, 0) + 1
                        notmf_list.append((mu, nu, lam))
print("Enumeration (Schur product in Sage), ordered triples (mu,nu,lam), |mu|+|nu|=|lam|=n (empty partitions included):")
for n in range(0, MAXN + 1):
    print("   n=%d: c=1: %d   c=1 and IsMaximalFilling: %d (of which mu,nu both nonempty: %d)   c=1 and NOT IsMaximalFilling: %d"
          % (n, n_c1.get(n, 0), n_mf.get(n, 0), n_mf_nontriv.get(n, 0), n_c1_notmf.get(n, 0)))
print("   enumeration time %.1fs" % (time.time() - t1)); sys.stdout.flush()

# ================================================================ CHECKS 2, 3, 4, 5
def diagram_search(mu, nu, lam, Jv, Mv):
    cm = [(mu, c) for c in cells(mu)] + [(nu, c) for c in cells(nu)]
    cl = [(lam, c) for c in cells(lam)]
    allc = cm + cl
    nm = len(cm)
    jh = [(Ka(jackUpper(sh, c)), Ka(jackLower(sh, c))) for sh, c in allc]
    mh = [(macUpper(sh, c), macLower(sh, c)) for sh, c in allc]
    n_wt0 = 0; n_jack = 0; n_both = 0; first = None
    for st in itertools.product((0, 1), repeat=len(allc)):
        if sum(st[:nm]) - sum(st[nm:]) != 0:
            continue
        n_wt0 += 1
        jv = Ra1(1)
        for k, s in enumerate(st):
            jv *= jh[k][s if k < nm else 1 - s]
        if Ka(jv) != Jv:
            continue
        n_jack += 1
        mv = Rqt(1)
        for k, s in enumerate(st):
            mv *= mh[k][s if k < nm else 1 - s]
        if K(mv) == Mv:
            n_both += 1
            if first is None:
                first = st
    return n_wt0, n_jack, n_both, first

t1 = time.time()
mac_fail = []; jack_fail = []; wt_fail = []
perN = {}
for (mu, nu, lam) in triples:
    n = sum(lam)
    D = maxFillDiagram(mu, nu, lam)
    Mv = pform(mac_weight, pmul(MJ[mu], MJ[nu]), MJ[lam])
    Jv = pform(jack_weight, pmul(JJ[mu], JJ[nu]), JJ[lam])
    Md = value(macHook, Rqt(1), mu, nu, lam, D)
    Jd = value(jackHook, Ra1(1), mu, nu, lam, D)
    okM = (K(Md) == Mv); okJ = (Ka(Jd) == Jv); w = weight(D)
    perN.setdefault(n, [0, 0, 0, 0])
    perN[n][0] += 1
    perN[n][1] += okM; perN[n][2] += okJ; perN[n][3] += (w == 0)
    tag = "mu=%s nu=%s lam=%s" % (mu, nu, lam)
    record('2.mac_pairing_eq_value', okM, tag + ("" if okM else "  pairing=%s  value=%s  ratio=%s  diagram %s" % (Mv, K(Md), (Mv / K(Md)).factor() if K(Md) != 0 else 'n/a', show_diagram(mu, nu, lam, D))), quiet=True)
    record('3.jack_pairing_eq_value', okJ, tag + ("" if okJ else "  pairing=%s  value=%s  ratio=%s  diagram %s" % (Jv, Ka(Jd), (Jv / Ka(Jd)).factor() if Ka(Jd) != 0 else 'n/a', show_diagram(mu, nu, lam, D))), quiet=True)
    record('4.weight_zero', w == 0, tag + ("" if w == 0 else "  weight=%d diagram %s" % (w, show_diagram(mu, nu, lam, D))), quiet=True)
    if not okM:
        mac_fail.append((mu, nu, lam, Mv, Jv))
print("")
print("Per size n = |lam|: [#qualifying triples, #Macdonald equal, #Jack equal, #weight 0]")
for n in sorted(perN):
    print("   n=%d: %s" % (n, perN[n]))
print("rowMax truncation (natural subtraction) occurred %d times" % TRUNC[0])
print("checks 2-4 time %.1fs" % (time.time() - t1)); sys.stdout.flush()

t1 = time.time()
for (mu, nu, lam, Mv, Jv) in mac_fail:
    if sum(lam) > 8:
        print("   check 5 skipped (size too large):", mu, nu, lam); continue
    n_wt0, n_jack, n_both, first = diagram_search(mu, nu, lam, Jv, Mv)
    record('5.weight0_diagram_matching_both', n_both > 0,
           "mu=%s nu=%s lam=%s: #wt0 diagrams=%d, #matching Jack=%d, #matching Jack and Macdonald=%d, first=%s"
           % (mu, nu, lam, n_wt0, n_jack, n_both, first))
if mac_fail:
    print("check 5 time %.1fs" % (time.time() - t1))

# ================================================================ CHECK 6: the docstring claims of MaximalFilling.lean
# For every triple with c=1: T0(i,j) = i + 1 - mu'_{j+1} on the cells of lam/mu is a Littlewood-Richardson
# tableau of weight nu (semistandard, reverse reading word a lattice word) IFF IsMaximalFilling(mu,nu,lam)
# (the Lean docstring says the unique LR tableau is then T0, and that IsMaximalFilling is equivalent to
# every column of lam/mu being filled 1,2,..,n_C from its top).  In the maximal filling case also
# c_j = largest entry of column j of T0 and r_i = largest entry of row i of T0 (0 for an empty row).
def T0_is_LR(mu, nu, lam):
    T = {}
    for i in range(len(lam)):
        for j in range(rowlen(mu, i), lam[i]):
            T[(i, j)] = i + 1 - collen(mu, j)
    if any(v < 1 for v in T.values()):
        return False, T
    for (i, j), v in T.items():
        if (i, j + 1) in T and T[(i, j + 1)] < v: return False, T
        if (i + 1, j) in T and T[(i + 1, j)] <= v: return False, T
    cnt = {}
    for i in range(len(lam)):
        for j in sorted([j for (ii, j) in T if ii == i], reverse=True):
            v = T[(i, j)]
            if v > 1 and cnt.get(v - 1, 0) <= cnt.get(v, 0): return False, T
            cnt[v] = cnt.get(v, 0) + 1
    wt = tuple(cnt.get(k, 0) for k in range(1, max(cnt) + 1)) if cnt else ()
    return wt == tuple(nu), T
t1 = time.time()
mf_set = set(triples)
n6 = 0
for (mu, nu, lam) in triples + notmf_list:
    ok_lr, T = T0_is_LR(mu, nu, lam)
    mf = (mu, nu, lam) in mf_set
    ok = (ok_lr == mf)
    if ok and mf:
        for j in range(rowlen(lam, 0)):
            col = [v for (i, jj), v in T.items() if jj == j]
            if (max(col) if col else 0) != colDiff(lam, mu, j): ok = False
        for i in range(len(lam)):
            row = [v for (ii, j), v in T.items() if ii == i]
            if (max(row) if row else 0) != rowMax(lam, mu, i): ok = False
    n6 += 1
    record('6.T0_is_LR_iff_maximal_filling', ok, "mu=%s nu=%s lam=%s IsMaximalFilling=%s T0 is LR tableau of weight nu: %s" % (mu, nu, lam, mf, ok_lr), quiet=True)
print("check 6: %d triples with c=1 (%.1fs)" % (n6, time.time() - t1))

# ================================================================ summary
print("")
for k in sorted(COUNTS):
    print("  %-34s pass=%d fail=%d" % (k, COUNTS[k][0], COUNTS[k][1]))
print("TOTAL time %.1fs" % (time.time() - T0))
if FAILS:
    print("SUMMARY: FAIL (%d failing cases); first: %s" % (len(FAILS), FAILS[0]))
    sys.exit(1)
print("SUMMARY: ALL PASS")
