# norm_formula_route.sage
#
# Date: 2026-12-06.
# Run:  cd <this directory> && /usr/local/bin/sage norm_formula_route.sage
#       MAXN=7 /usr/local/bin/sage norm_formula_route.sage        (larger range)
#
# Evidence for the route of ../norm_formula_plan.md (Macdonald's norm formula VI (6.19) from the
# duality varpi(J_tau) = e_tau J_tau' and a mixed pairing at the parameters (1/t, t)).
# Exact arithmetic over Q(q,t).  Conventions as in the Lean files:
#   * symmetric functions in the power-sum basis; macWeight(q',t')(rho) = z_rho prod (1-q'^k)/(1-t'^k);
#     macForm(q',t')(f,g) = sum_rho f_rho g_rho macWeight(q',t')(rho).
#   * sigma = dualAut: q -> 1/t, t -> 1/q on coefficients.  gammaK k = (1 - t^-k)/(1 - q^k).
#     varpi(f) = sum_rho sigma(f_rho) gamma_rho p_rho.
#   * cells (i,j) from 0, arm = rowLen i - j - 1, leg = colLen j - i - 1.
#     macUpper = 1 - q^(a+1) t^l, macLower = 1 - q^a t^(l+1), macC = prod macLower,
#     c'_lam = prod macUpper, J = macC * P.
#     nPart(tau) = sum of legs = sum_i i*tau_i (rows from 0).
#     dualFactor(tau) = e_tau = q^(-nPart(tau)-|tau|) t^(-nPart(tau')-|tau|).
#   * P_lam is Sage's macdonald(q,t).P(); macdonald_conventions.sage checked that it is the unique
#     family with IsMacdonaldP for |lam| <= 7.
#
# CHECKS, for all partitions of n <= MAXN (default 6):
#   E1  macForm(q,t)(varpi f, g) = macForm(1/t,t)(sigma f, g), for f = P_tau, g = P_mu (all tau, mu).
#   E2  g_n(1/t, t) = (-t)^n e_n, with g_n from the recursion of CauchyKernel.gFun.
#   E3  macForm(1/t,t)(e_kappa, m_mu) = (-t)^(-n) delta.
#   E5  G[mu][nu] := macForm(1/t,t)(sigma P_mu, P_nu') is 0 unless nu <= mu (dominance), and
#       G[mu][mu] = (-t)^(-n).
#   D4  varpi(J_tau) = e_tau J_tau'   (the library's varpi_macJ; convention check).
#   E7  sigma(c_tau) = (-t)^|tau| e_tau c'_tau'.
#   E8  <P_lam, P_lam>_{q,t} = c'_lam / c_lam = (-t)^(-n) sigma(c_lam') / (e_lam' c_lam).
# CONTROLS (each must produce at least one mismatch, else the script FAILS):
#   K1  E5 with P_nu in place of P_nu' (no conjugation).
#   K2  E1/E5 with the parameters (t, 1/t) in place of (1/t, t).
#   K3  D4 with sigma replaced by the swap q <-> t (no inversion).
#   (E1 and E5 hold for any coefficient map and any monic triangular first argument, so sigma is
#   tested only through D4 and E7.)
#
# A finite check is evidence, not a proof.  Exit status is nonzero if any check fails.

import os, sys, time
from sage.all import *

MAXN = int(os.environ.get('MAXN', '6'))
print("MAXN =", MAXN)
T0 = time.time()
FAILS = []
COUNTS = {}

def record(check, ok, msg=""):
    COUNTS.setdefault(check, [0, 0])
    COUNTS[check][0 if ok else 1] += 1
    if not ok:
        print("FAIL", check, msg)
        FAILS.append((check, msg))

R = PolynomialRing(QQ, 'q,t')
K = FractionField(R)
q, t = K.gens()

def sigma(c):
    c = K(c)
    return c.numerator()(1/t, 1/q) / c.denominator()(1/t, 1/q)

def swapqt(c):
    c = K(c)
    return c.numerator()(t, q) / c.denominator()(t, q)

Sym = SymmetricFunctions(K)
p = Sym.p(); m = Sym.m(); e = Sym.e()
Mac = Sym.macdonald(q=q, t=t)
P = Mac.P(); J = Mac.J()

def todict(f):
    return {tuple(rho): K(c) for rho, c in p(f)}

def weight(rho, qq, tt):
    w = K(Partition(list(rho)).centralizer_size())
    for k in rho:
        w *= (1 - qq**k) / (1 - tt**k)
    return w

def form(f, g, qq, tt):
    return sum((c * g.get(rho, 0) * weight(rho, qq, tt) for rho, c in f.items()), K(0))

def gammaK(k):
    return (1 - t**(-k)) / (1 - q**k)

def varpi(f, sig=sigma):
    out = {}
    for rho, c in f.items():
        g = K(1)
        for k in rho:
            g *= gammaK(k)
        out[rho] = sig(c) * g
    return out

def mapc(f, sig=sigma):
    return {rho: sig(c) for rho, c in f.items()}

def scal(a, f):
    return {rho: a * c for rho, c in f.items()}

def eq(f, g):
    keys = set(f) | set(g)
    return all(K(f.get(k, 0)) == K(g.get(k, 0)) for k in keys)

def cells(mu):
    return [(i, j) for i in range(len(mu)) for j in range(mu[i])]

def arm(mu, c):
    return mu[c[0]] - c[1] - 1

def leg(mu, c):
    return sum(1 for x in mu if x > c[1]) - c[0] - 1

def macC(mu):
    return prod([1 - q**arm(mu, c) * t**(leg(mu, c) + 1) for c in cells(mu)], K(1))

def macCp(mu):
    return prod([1 - q**(arm(mu, c) + 1) * t**leg(mu, c) for c in cells(mu)], K(1))

def nPart(mu):
    return sum(i * x for i, x in enumerate(mu))

def conj(mu):
    return tuple(Partition(list(mu)).conjugate())

def dualFactor(tau):
    n = sum(tau)
    return q**(-nPart(tau) - n) * t**(-nPart(conj(tau)) - n)

def domle(mu, lam):
    s1 = s2 = 0
    for i in range(max(len(mu), len(lam))):
        s1 += mu[i] if i < len(mu) else 0
        s2 += lam[i] if i < len(lam) else 0
        if s1 > s2:
            return False
    return True

# E2: g_n(1/t, t) from the recursion n g_n = sum_r (1-t'^r)/(1-q'^r) p_r g_{n-r}
def gfun_list(qq, tt, N):
    gs = [p.one()]
    for n in range(1, N + 1):
        s = p.zero()
        for r in range(1, n + 1):
            s += ((1 - tt**r) / (1 - qq**r)) * p[r] * gs[n - r]
        gs.append(s / n)
    return gs

gs = gfun_list(1/t, t, MAXN)
for n in range(0, MAXN + 1):
    record("E2", p(gs[n]) == (-t)**n * p(e[n]) if n > 0 else gs[n] == p.one(), "n=%d" % n)

controls = {"K1": 0, "K2": 0, "K3": 0}

for n in range(1, MAXN + 1):
    pts = [tuple(x) for x in Partitions(n)]
    Pd = {mu: todict(P[list(mu)]) for mu in pts}
    Jd = {mu: todict(J[list(mu)]) for mu in pts}
    md = {mu: todict(m[list(mu)]) for mu in pts}
    ed = {mu: todict(e[list(mu)]) for mu in pts}
    unit = (-t)**(-n)
    # E3
    for ka in pts:
        for mu in pts:
            val = form(ed[ka], md[mu], 1/t, t)
            record("E3", val == (unit if ka == mu else 0), "kappa=%s mu=%s" % (ka, mu))
    # E1 and K2
    for tau in pts:
        vt = varpi(Pd[tau])
        st = mapc(Pd[tau])
        for mu in pts:
            lhs = form(vt, Pd[mu], q, t)
            record("E1", lhs == form(st, Pd[mu], 1/t, t), "tau=%s mu=%s" % (tau, mu))
            if lhs != form(st, Pd[mu], t, 1/t):
                controls["K2"] += 1
    # E5 and K1
    for mu in pts:
        smu = mapc(Pd[mu])
        for nu in pts:
            G = form(smu, Pd[conj(nu)], 1/t, t)
            if mu == nu:
                record("E5", G == unit, "diag mu=%s G=%s" % (mu, G))
            elif not domle(nu, mu):
                record("E5", G == 0, "mu=%s nu=%s G=%s" % (mu, nu, G))
            G1 = form(smu, Pd[nu], 1/t, t)
            if mu == nu and G1 != unit:
                controls["K1"] += 1
    # D4, E7, E8
    for tau in pts:
        tc = conj(tau)
        record("D4", eq(varpi(Jd[tau]), scal(dualFactor(tau), Jd[tc])), "tau=%s" % (tau,))
        if not eq(varpi(Jd[tau], swapqt), scal(dualFactor(tau), Jd[tc])):
            controls["K3"] += 1
        record("E7", sigma(macC(tau)) == (-t)**n * dualFactor(tau) * macCp(tc), "tau=%s" % (tau,))
        norm = form(Pd[tau], Pd[tau], q, t)
        record("E8", norm == macCp(tau) / macC(tau), "lam=%s" % (tau,))
        record("E8", norm == unit * sigma(macC(tc)) / (dualFactor(tc) * macC(tau)), "lam=%s (assembly)" % (tau,))
    print("n = %d done, %.1f s" % (n, time.time() - T0))

for k, v in controls.items():
    ok = v > 0
    print("control %s: %d mismatches (%s)" % (k, v, "fails as it should" if ok else "DID NOT FAIL"))
    record("control-" + k, ok, "")

print()
for k in sorted(COUNTS):
    print("%-12s pass %5d  fail %3d" % (k, COUNTS[k][0], COUNTS[k][1]))
print("total time %.1f s" % (time.time() - T0))
if FAILS:
    print("FAILURES:", len(FAILS))
    sys.exit(1)
print("ALL PASS")
