"""Exact checks of the normal weights of a hook triple.

For a hook mu = (r+1, 1^l) and nu <= lam with lam/nu without a 2 x 2 square, |lam/nu| = r+l+1,
a = r - e_h >= 0, b = l - e_v >= 0, the normal character is

  E = ch T_nu + ch T_mu + ch T_lam + Q_W conj Q_W
        - windowFree(nu, lam) - ch(residual) - ch(chart changes) - ch(free),

with the residual, chart and free weights of rankBlockData (StanleyConj/HookRibbonRank.lean)
and the free weights of the window, computed below.  The script checks, for every such triple
with |lam| <= nmax:

  1. E is effective, has 2|lam| - p^2 - 1 terms (p = a+b+1), and every monomial u^al v^be of E
     has al*be <= 0 and (al, be) != (0, 0);
  2. the multiset of (|al|, |be|) is that of the linear factors of formula (2) of Codex's
     bdd_hook_ribbons.md, section 3 (unpublished, 52e4bc7): the exterior factor,
     W, C, A_r and B_l;
  3. E is the character of hookNormalWts r l nu lam (StanleyConj/HookRibbonBalance.lean):
     (i, 0) for 1 <= i <= r, (0, j) for 1 <= j <= l, the mixed weights mixL, mixU of the boxes
     of nu outside the active rows or outside the active columns, and (1, 1) + deg x - deg y
     for the pairs of NormalPair (StanleyConj/HookRibbonNormal.lean).

  4. with the source and target ends ordered by decreasing content col - row, the nodes
     X_j = q^(c+1) t^(-r) of the source ends (r, c) and Y_i = q^c t^(-r) of the target ends are
     physical (PhysicalNodes, StanleyConj/HookRibbonWindow.lean), and the signed unit that
     compares the K-polynomial at these nodes with the Macdonald coefficient is 1:
       (-1)^|lam| * macMono(nu, mu, lam) * normalUnit * zShift a b X Y = 1,
     where normalUnit is the product of -q^(-|al|) t^(-|be|) over the normal weights (al, be)
     with be > 0.

Check 3 is proved in Lean (SymFun.HookRibbon.rank_balance_char), and so is the sign condition
of check 1 (SymFun.HookRibbon.normalSign_hook).  The count of check 1 and checks 2 and 4 are
not proved in Lean.

Conventions follow the Lean library: a cell is (row, col), cellWt = col*e1 + row*e2, and a
character is a dict {(alpha, beta): coefficient} for u^alpha v^beta.  Pure Python 3, exact
integer arithmetic.

Usage:  python3 checks/hook_bdd_geometric_normal_weights.py [nmax]

Recorded runs (21 Dec 2026, Python 3):
  nmax = 9:   triples 2017, bad 0 (check 1), mismatches 0 (check 2), mismatches 0 (check 3)
  nmax = 10:  triples 3793, bad 0 (check 1), mismatches 0 (check 2), mismatches 0 (check 3)
  nmax = 13:  triples 21454, bad 0 (check 1), mismatches 0 (check 2), mismatches 0 (check 3)
With check 4 (21 Dec 2026):
  nmax = 13:  triples 21454, all four counts of failures 0
"""
import sys
from collections import Counter
from itertools import product
from math import comb

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def cells(p):
    return {(i, j) for i, r in enumerate(p) for j in range(r)}

def add(*chs):
    out = Counter()
    for ch in chs:
        for k, v in ch.items():
            out[k] += v
    return Counter({k: v for k, v in out.items() if v != 0})

def scal(c, ch):
    return Counter({k: c * v for k, v in ch.items()})

def mul(a, b):
    out = Counter()
    for (k1, v1), (k2, v2) in product(a.items(), b.items()):
        out[(k1[0] + k2[0], k1[1] + k2[1])] += v1 * v2
    return Counter({k: v for k, v in out.items() if v != 0})

def conj(a):
    return Counter({(-k[0], -k[1]): v for k, v in a.items()})

def mono(al, be):
    return Counter({(al, be): 1})

def q(S):
    out = Counter()
    for (i, j) in S:
        out[(j, i)] += 1
    return out

def tan(p):
    out = Counter()
    cl = cells(p)
    for (i, j) in cl:
        arm = p[i] - j - 1
        leg = sum(1 for (i2, j2) in cl if j2 == j and i2 > i)
        out[(arm + 1, -leg)] += 1
        out[(-arm, leg + 1)] += 1
    return out

ONE = mono(0, 0); U = mono(1, 0); Vv = mono(0, 1)
KAPPA = mul(add(ONE, scal(-1, U)), add(ONE, scal(-1, Vv)))

def data(nu, lam, r, l):
    """Return None if the triple is outside the model, else a dict of the pieces."""
    cn, cl = cells(nu), cells(lam)
    if not cn <= cl: return None
    W = cl - cn
    if len(W) != r + l + 1: return None
    sx = lambda c: (c[0], c[1] + 1)
    sy = lambda c: (c[0] + 1, c[1])
    for c in W:
        if sx(c) in W and sy(c) in W and sx(sy(c)) in W: return None
    H = {c for c in W if sx(c) in W}
    V = {c for c in W if sy(c) in W}
    S = {c for c in W if sx(c) not in W and all(sy(d) != c for d in W)}
    T = {c for c in W if sy(c) not in W and all(sx(d) != c for d in W)}
    a, b = r - len(H), l - len(V)
    if a < 0 or b < 0: return None
    p = len(S)
    assert len(T) == p and a + b + 1 == p
    return dict(W=W, H=H, V=V, S=S, T=T, a=a, b=b, p=p)

def normal(nu, lam, r, l):
    d = data(nu, lam, r, l)
    if d is None: return None
    W, H, V, S, T, a, b, p = (d[k] for k in "W H V S T a b p".split())
    hook = (r + 1,) + (1,) * l
    QW, QH, QV, QS, QT, Qn = q(W), q(H), q(V), q(S), q(T), q(cells(nu))
    lhs = add(tan(nu), tan(hook), tan(lam), mul(QW, conj(QW)))
    wfree = add(tan(nu), mul(add(ONE, scal(-1, mul(KAPPA, Qn))), conj(QW)))
    sS = (sum(c[1] for c in S) - sum(c[1] for c in T), sum(c[0] for c in S) - sum(c[0] for c in T))
    assert sS == (len(H), -len(V))
    res = add(mul(U, mul(QS, conj(QT))), mul(Vv, mul(QT, conj(QS))),
              mono(sS[0] + a + 1, sS[1] - b), mono(-a - sS[0], b + 1 - sS[1]))
    chart = add(*[mono(1, -j) for j in range(l)], *[mono(-i, 1) for i in range(r)])
    # row blocks R1 = u Q_H, R2 = Q_V, R3 = Q_T ; column blocks C1 = Q_H, C2 = v Q_V, C3 = Q_S
    R1, R2, R3 = mul(U, QH), QV, QT
    C1, C2, C3 = QH, mul(Vv, QV), QS
    assert add(R1, R2, R3) == QW and add(C1, C2, C3) == QW
    free = add(mul(U, mul(C1, conj(R1))), mul(U, mul(add(C2, C3), conj(R1))),
               mul(U, mul(C1, conj(add(R2, R3)))),
               mul(Vv, mul(R2, conj(C2))), mul(Vv, mul(R3, conj(C2))), mul(Vv, mul(R2, conj(C3))))
    E = add(lhs, scal(-1, wfree), scal(-1, res), scal(-1, chart), scal(-1, free))
    return E, d


def codex(nu, lam, r, l):
    cn, cl = cells(nu), cells(lam)
    W = cl - cn
    ncol = lam[0]
    colN = [sum(1 for x in nu if x > j) for j in range(ncol)]
    colL = [sum(1 for x in lam if x > j) for j in range(ncol)]
    rowN = lambda i: nu[i] if i < len(nu) else 0
    act_cols = [j for j in range(ncol) if colL[j] > colN[j]]
    act_rows = {i for (i, j) in W}
    out = Counter()
    # exterior
    for (i, j) in cn:
        aN, aL = rowN(i) - j - 1, lam[i] - j - 1
        lN, lL = colN[j] - i - 1, colL[j] - i - 1
        if j not in act_cols:
            out[(aN, lL + 1)] += 1; out[(aL + 1, lN)] += 1
        elif i not in act_rows:
            out[(aN, lL + 1)] += 1; out[(aL + 1, lN)] += 1
    n = len(act_cols)
    c = [j + 1 for j in act_cols]            # physical indices from 1
    V = [colN[j] for j in act_cols]; L = [colL[j] for j in act_cols]
    h = [L[i] - V[i] for i in range(n)]
    for i in range(n):
        for j in range(n):
            for d in range(1, h[max(i, j)]):
                if i <= j: out[(1 - c[i] + c[j], L[i] - V[j] - 1 - d)] += 1
                else: out[(c[i] - c[j] - 1, V[j] + 1 + d - L[i])] += 1
    F = [i for i in range(1, n) if L[i] == V[i - 1] + 1]
    S = [i for i in range(n) if i not in F]
    T = [i for i in range(n) if (i + 1) not in F]
    for i in F:
        for j in T:
            if j >= i: out[(c[j] - c[i], L[i] - V[j])] += 1
        for b in S:
            if b > i: out[(c[b] - c[i] + 1, L[i] - L[b] - 1)] += 1
    for i in range(1, r + 1): out[(i, 0)] += 1
    for j in range(1, l + 1): out[(0, j)] += 1
    return out


def explicit(nu, lam, r, l):
    cn, cl = cells(nu), cells(lam)
    W = cl - cn
    rowN = lambda i: nu[i] if i < len(nu) else 0
    rowL = lambda i: lam[i] if i < len(lam) else 0
    colN = lambda j: sum(1 for x in nu if x > j)
    colL = lambda j: sum(1 for x in lam if x > j)
    act_r = {i for (i, j) in W}; act_c = {j for (i, j) in W}
    out = Counter()
    for i in range(1, r + 1): out[(i, 0)] += 1
    for j in range(1, l + 1): out[(0, j)] += 1
    for (i, j) in cn:
        if i in act_r and j in act_c: continue
        out[(j + 1 - rowN(i), colL(j) - i)] += 1          # mixL
        out[(rowL(i) - j, i + 1 - colN(j))] += 1          # mixU
    hasR = lambda c: (c[0], c[1] + 1) in W
    hasU = lambda c: (c[0] + 1, c[1]) in W
    hasL = lambda c: c[1] > 0 and (c[0], c[1] - 1) in W
    hasD = lambda c: c[0] > 0 and (c[0] - 1, c[1]) in W
    isS = lambda c: not hasR(c) and not hasD(c)
    isT = lambda c: not hasU(c) and not hasL(c)
    ct = lambda c: c[1] - c[0]
    for x in W:
        for y in W:
            w = (1 + x[1] - y[1], 1 + x[0] - y[0])
            if ct(y) < ct(x) and ((hasU(x) and not hasU(y)) or (isT(x) and hasL(y))): out[w] += 1
            if ct(x) < ct(y) and ((not hasD(x) and hasD(y)) or (hasR(x) and isS(y))): out[w] += 1
    return out


# Laurent monomials with sign for check 4: (sign, exponent of q, exponent of t).
def mmul(*ms):
    s, a, b = 1, 0, 0
    for (s2, a2, b2) in ms: s, a, b = s * s2, a + a2, b + b2
    return (s, a, b)

def minv(m): return (m[0], -m[1], -m[2])

def mpow(m, k): return (m[0] if k % 2 else 1, m[1] * k, m[2] * k)

def plane(al, be):
    """planeChar of al*e1 + be*e2: q^al t^(-be)."""
    return (1, al, -be)

def is_mono(m): return m[0] == 1 and m[1] >= 0 and m[2] >= 0

def unit(nu, lam, r, l, d, E):
    """Return (nodes are physical, signed unit of HookModelNodes) for the ends ordered by
    decreasing content.  E is the list of normal weights with multiplicities."""
    S, T, a, b, p = d['S'], d['T'], d['a'], d['b'], d['p']
    ct = lambda c: c[1] - c[0]
    src = sorted(S, key=ct, reverse=True)
    tgt = sorted(T, key=ct, reverse=True)
    X = [plane(c[1] + 1, c[0]) for c in src]
    Y = [plane(c[1], c[0]) for c in tgt]
    phys = all(is_mono(mmul(X[i], (1, -1, 0), minv(Y[i]))) for i in range(p)) and \
        all(is_mono(mmul(Y[i], (1, 0, -1), minv(X[i + 1]))) for i in range(p - 1))
    hook = (r + 1,) + (1,) * l
    cn, ch, cl = cells(nu), cells(hook), cells(lam)
    arm = lambda P, c: P[c[0]] - c[1] - 1
    leg = lambda C, c: sum(1 for (i2, j2) in C if j2 == c[1] and i2 > c[0])
    mac = (1, sum(arm(nu, c) for c in cn) + sum(arm(hook, c) for c in ch),
           sum(leg(cl, c) + 1 for c in cl))
    nun = (1, 0, 0)
    for (al, be), m in E.items():
        if be > 0: nun = mmul(nun, mpow((-1, -abs(al), -abs(be)), m))
    tri = comb(p + 1, 2)
    c = (1, 0, 0)
    for i in range(p):
        for j in range(i + 1, p): c = mmul(c, X[j], minv(Y[i]))
    dd = (1, 0, 0)
    for i in range(p): dd = mmul(dd, X[i], minv(Y[i]))
    e = tri - comb(b + 1, 2)
    z = mmul(((-1) ** (tri - a), 0, 0), ((-1) ** (p * p + 1), 0, 0), (1, e, -e), c,
             minv(mpow(dd, a + 1)))
    return phys, mmul(((-1) ** sum(lam), 0, 0), mac, nun, z)


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    tot = bad1 = bad2 = bad3 = bad4 = 0
    for N in range(1, nmax + 1):
        for lam in partitions(N):
            for k in range(1, N + 1):
                for nu in partitions(N - k):
                    for r in range(k):
                        l = k - 1 - r
                        out = normal(nu, lam, r, l)
                        if out is None: continue
                        E, d = out
                        tot += 1
                        ok = all(v > 0 for v in E.values())
                        cnt = sum(E.values()) == 2 * N - d['p'] ** 2 - 1
                        quad = all(al * be <= 0 and (al, be) != (0, 0) for (al, be) in E)
                        if not (ok and cnt and quad):
                            bad1 += 1
                            if bad1 < 6: print("BAD", nu, lam, r, l, ok, cnt, quad, dict(E))
                        absE = Counter()
                        for (al, be), m in E.items(): absE[(abs(al), abs(be))] += m
                        C = codex(nu, lam, r, l)
                        if absE != C or any(x < 0 or y < 0 for (x, y) in C):
                            bad2 += 1
                            if bad2 < 6: print("MISMATCH 2", nu, lam, r, l)
                        if explicit(nu, lam, r, l) != E:
                            bad3 += 1
                            if bad3 < 6: print("MISMATCH 3", nu, lam, r, l)
                        phys, un = unit(nu, lam, r, l, d, E)
                        if not phys or un != (1, 0, 0):
                            bad4 += 1
                            if bad4 < 6: print("UNIT 4", nu, lam, r, l, phys, un)
    print("triples", tot, "bad", bad1, "mismatches(2)", bad2, "mismatches(3)", bad3,
          "unit(4)", bad4)
    sys.exit(1 if bad1 or bad2 or bad3 or bad4 else 0)
