# Mirror of the Lean definitions of StanleyConj/MWRule.lean (rows and columns from 0),
# written to test, before writing Lean:
#  (1) that the definitions reproduce the 9 test vectors;
#  (2) whether rule_spec needs the order of the columns: the label identity is tested on
#      column lists in random order (ColCond holds, the list need not be semistandard).
import json, os, random, sys
from collections import Counter
from itertools import product

CODE = os.environ.get('MW23_CODE', '.')  # directory of the module mw23_rule and its test vectors
sys.path.insert(0, CODE)
from mw23_rule import unique_tableaux, random_unique_tableau

TV = os.path.join(CODE, 'mw23_rule_testvectors.json')

def dedup_last(l):
    # Mathlib List.dedup keeps the last occurrence
    out = []
    for i, x in enumerate(l):
        if x not in l[i + 1:]:
            out.append(x)
    return out

class Y:
    def __init__(self, cols):
        self.cols = [frozenset(c) for c in cols]
    def N(self, j, k):
        return sum(1 for C in self.cols if k in C and j not in C)
    def chi(self, j):
        return sum(1 for C in self.cols if j in C)
    def rows(self):
        ent = set().union(*self.cols) if self.cols else set()
        return max((x + 1 for x in ent), default=0)
    def block(self, L):
        return [C for C in self.cols if len(C) == L]
    def bigClasses(self, L, a):
        bl = self.block(L)
        return [S for S in dedup_last(bl) if a < bl.count(S)]
    def lengths(self):
        return sorted(set(len(C) for C in self.cols))

def rowlen(p, i):
    return p[i] if i < len(p) else 0

def tsub(a, b):            # truncated subtraction of N
    return max(0, a - b)

def partALam(Yt, mu, lam, c):
    j, col = c
    for k in range(Yt.rows()):
        if not j < k:
            continue
        if rowlen(lam, k) - Yt.N(j, k) <= col < rowlen(lam, k):
            lo = rowlen(mu, k + 1) + Yt.chi(j)
            if not (lo <= col < lo + Yt.N(j, k + 1)):
                return True
    return False

def partAMu(Yt, mu, lam, c):
    j, col = c
    for k in range(Yt.rows()):
        if not j < k:
            continue
        if rowlen(mu, k) <= col < rowlen(mu, k) + Yt.N(j, k):
            exc = (j + 2 <= k and
                   rowlen(lam, k - 1) - Yt.N(j, k - 1) <= col + Yt.chi(j) < rowlen(lam, k - 1))
            if not exc:
                return True
    return False

def consecutive(l):
    return list(zip(l, l[1:]))

def partBNu(Yt, nu, c):
    for L in Yt.lengths():
        for a in range(len(Yt.block(L))):
            if Yt.bigClasses(L, a) == [] and c == (tsub(L, 1), tsub(tsub(rowlen(nu, tsub(L, 1)), 1), a)):
                return True
    return False

def partBLam(Yt, lam, c):
    for L in Yt.lengths():
        for a in range(len(Yt.block(L))):
            for S, R in consecutive(Yt.bigClasses(L, a)):
                for p in S - R:
                    if a < rowlen(lam, p) - rowlen(lam, p + 1) and c == (p, tsub(tsub(rowlen(lam, p), 1), a)):
                        return True
    return False

def partBMu(Yt, mu, lam, c):
    for L in Yt.lengths():
        for a in range(len(Yt.block(L))):
            for S, R in consecutive(Yt.bigClasses(L, a)):
                for p in S - R:
                    if not (a < rowlen(lam, p) - rowlen(lam, p + 1)) and c == (p, tsub(tsub(rowlen(mu, p), 1), a)):
                        return True
    return False

def cells(p):
    return [(i, c) for i in range(len(p)) for c in range(p[i])]

def conj(p):
    return [sum(1 for x in p if x > c) for c in range(p[0])] if p and p[0] > 0 else []

def arm_leg(p, c):
    pc = conj(p)
    return p[c[0]] - c[1] - 1, pc[c[1]] - c[0] - 1

def rule(Yt, mu, nu, lam):
    Umu = {c for c in cells(mu) if partAMu(Yt, mu, lam, c) and not partBMu(Yt, mu, lam, c)}
    Unu = {c for c in cells(nu) if partBNu(Yt, nu, c)}
    Ulam = {c for c in cells(lam) if partALam(Yt, mu, lam, c) or partBLam(Yt, lam, c)}
    return Umu, Unu, Ulam

def labels_diagram(mu, nu, lam, Umu, Unu, Ulam):
    cnt = Counter()
    for p, Us, s in ((mu, Umu, -1), (nu, Unu, -1), (lam, Ulam, 1)):
        p = [x for x in p if x > 0]
        for c in Us:
            cnt[arm_leg(p, c)] += s
    return +cnt, +(-cnt)

def labels_pairform(Yt, mu, lam):
    cnt = Counter()
    for L in Yt.lengths():
        for a in range(len(Yt.block(L))):
            cnt[(a, 0)] += len(Yt.bigClasses(L, a)) - 1
    for k in range(Yt.rows()):
        for j in range(k):
            for x in range(Yt.N(j, k)):
                cnt[(rowlen(lam, j) - rowlen(lam, k) + x, k - j)] += 1
                cnt[(rowlen(mu, j) - rowlen(mu, k) - 1 - x, k - j - 1)] -= 1
    return +cnt, +(-cnt)

def check(cols, mu):
    Yt = Y(cols)
    n = max(Yt.rows(), len(mu))
    mu = list(mu) + [0] * (n - len(mu))
    lam = [mu[j] + Yt.chi(j) for j in range(n)]
    kmax = max(len(C) for C in Yt.cols)
    nu = [sum(1 for C in Yt.cols if r < len(C)) for r in range(kmax)]
    lamt = [x for x in lam if x > 0]
    mut = [x for x in mu if x > 0]
    Umu, Unu, Ulam = rule(Yt, mut, nu, lamt)
    wt0 = len(Ulam) == len(Umu) + len(Unu)
    return wt0 and labels_diagram(mut, nu, lamt, Umu, Unu, Ulam) == labels_pairform(Yt, mut, lamt)

if __name__ == '__main__':
    tv = json.load(open(TV))
    for i, case in enumerate(tv):
        Yt = Y(case['columns'])
        mu = [x for x in case['mu'] if x > 0]
        lam = [x for x in case['lam'] if x > 0]
        nu = case['nu']
        Umu, Unu, Ulam = rule(Yt, mu, nu, lam)
        exp_mu = set(map(tuple, case['partA_mu'])) - set(map(tuple, case['partB_mu_back_to_L']))
        exp_lam = set(map(tuple, case['partA_lam'])) | set(map(tuple, case['partB_lam']))
        ok = (Umu == set(map(tuple, case['U_mu'])) == exp_mu and
              Unu == set(map(tuple, case['U_nu'])) and
              Ulam == set(map(tuple, case['U_lam'])) == exp_lam)
        print('test vector', i, 'OK' if ok else 'FAIL')
        assert ok

    rng = random.Random(20261206)
    def mu_from_slack(cols, delta):
        Yt = Y(cols)
        n = Yt.rows()
        mu = [0] * (n + 1)
        for j in range(n - 1, -1, -1):
            mu[j] = mu[j + 1] + (Yt.N(j, j + 1) if j < n - 1 else 0) + delta[j]
        return mu[:n]
    tot = 0
    for (n, mc, D) in [(3, 5, 2), (4, 4, 1), (5, 3, 1)]:
        for cols in unique_tableaux(n, mc):
            cols0 = [tuple(x - 1 for x in c) for c in cols]
            for delta in product(range(D + 1), repeat=n):
                mu = mu_from_slack(cols0, delta)
                for rep in range(2):
                    perm = cols0[:] if rep == 0 else rng.sample(cols0, len(cols0))
                    assert check(perm, mu), (perm, mu)
                    tot += 1
    print('exhaustive range, original order and one random order:', tot, 'cases, identity holds')
    tot = 0
    for trial in range(3000):
        n = rng.choice([5, 6, 7])
        cols = random_unique_tableau(n, rng.choice([4, 6, 8]), rng)
        cols0 = [tuple(x - 1 for x in c) for c in cols]
        delta = [rng.choice([0, 0, 1, 2, 4]) for _ in range(max(x for c in cols0 for x in c) + 1)]
        mu = mu_from_slack(cols0, delta)
        perm = rng.sample(cols0, len(cols0))
        assert check(perm, mu), (perm, mu)
        tot += 1
    print('random larger tableaux, columns in random order:', tot, 'cases, identity holds')
