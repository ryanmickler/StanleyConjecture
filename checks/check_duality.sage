# Exact check of the duality route for congruences.tex Prop. 7 (lean/stanley/external_results_plan.md §6).
# Evidence, not a proof. Run: /usr/local/bin/sage check_duality.sage [NMAX], default NMAX = 4.
# Conventions: congruences.tex section 3/4.  J# normalised by J#_mu(q^mu) = u_mu j_mu,
# p°_k(q^lam) = sum_{i>=0} t^{-k i}(q^{k lam_i} - 1), <p_rho,p_rho> = z_rho prod (1-q^rho_i)/(1-t^rho_i).
# sigma: q -> 1/t, t -> 1/q.  varpi: sigma on coefficients, p_k -> gamma_k p_k, gamma_k=(1-t^-k)/(1-q^k).
import sys, itertools
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4

R0 = PolynomialRing(QQ, ['q','t']); qq, tt = R0.gens()
K = R0.fraction_field(); q = K(qq); t = K(tt)
hom0 = R0.hom([1/t, 1/q], K)
def sig(c):
    c = K(c); return hom0(c.numerator())/hom0(c.denominator())

def is_laurent(c):
    c = K(c)
    if c == 0: return True
    d = c.denominator()
    return len(d.monomials()) == 1

def parts(n): return [Partition(list(l)) for l in Partitions(n)]
def parts_upto(n): return [lam for k in range(n+1) for lam in parts(k)]

def npart(lam): return sum(i*lam[i] for i in range(len(lam)))
def jnorm(lam):
    return prod([(1 - q**lam.arm_length(i,j)*t**(lam.leg_length(i,j)+1))*
                 (1 - q**(lam.arm_length(i,j)+1)*t**lam.leg_length(i,j)) for (i,j) in lam.cells()], K(1))
def ufac(lam): return (-1)**lam.size() * q**npart(lam.conjugate()) * t**(-2*npart(lam))

pc_cache = {}
def pcirc_at(k, lam):
    key = (k, tuple(lam))
    if key not in pc_cache:
        pc_cache[key] = sum([t**(-k*i)*(q**(k*lam[i]) - 1) for i in range(len(lam))], K(0))
    return pc_cache[key]
def Pcirc_at(kap, lam): return prod([pcirc_at(k, lam) for k in kap], K(1))
def ev(F, lam): return sum([c*Pcirc_at(kap, lam) for kap, c in F.items()], K(0))
def mul(F, G):
    H = {}
    for a, c in F.items():
        for b, d in G.items():
            k = Partition(sorted(list(a)+list(b), reverse=True))
            H[k] = H.get(k, K(0)) + c*d
    return {k: v for k, v in H.items() if v != 0}

# interpolation: J#_mu
Js = {}
for n in range(NMAX+1):
    basis = parts_upto(n)
    A = matrix(K, [[Pcirc_at(kap, lam) for kap in basis] for lam in basis])
    Ainv = A.inverse()
    for mu in parts(n):
        rhs = vector(K, [ufac(mu)*jnorm(mu) if lam == mu else 0 for lam in basis])
        sol = Ainv*rhs
        Js[mu] = {basis[i]: sol[i] for i in range(len(basis)) if sol[i] != 0}
print("J# computed up to size", NMAX)

Sym = SymmetricFunctions(K); p = Sym.p(); Jmac = Sym.macdonald(q=q, t=t).J()
def pcoeffs(f): return {Partition(list(r)): c for r, c in p(f)}
Jp = {lam: pcoeffs(Jmac(lam)) for lam in parts_upto(NMAX) if lam.size() > 0}
Jp[Partition([])] = {Partition([]): K(1)}

fails = 0
def check(cond, msg):
    global fails
    if not cond:
        fails += 1; print("FAIL:", msg)

# (K1) top part of J#_lam is J_lam ; J# Laurent
for lam in parts_upto(NMAX):
    top = {k: c for k, c in Js[lam].items() if k.size() == lam.size()}
    check(top == {k: c for k, c in Jp[lam].items()}, "K1 %s" % lam)
    check(all(is_laurent(c) for c in Js[lam].values()), "J# Laurent %s" % lam)
print("K1 and J# Laurent checked")

def gam(k): return (1 - t**(-k))/(1 - q**k)
def varpi(F): return {k: sig(c)*prod([gam(i) for i in k], K(1)) for k, c in F.items()}
def ratio_const(F, G):
    # returns c with F = c G, or None
    keys = set(F) | set(G)
    c = None
    for k in keys:
        a = F.get(k, K(0)); b = G.get(k, K(0))
        if b == 0:
            if a != 0: return None
            continue
        r = a/b
        if c is None: c = r
        elif r != c: return None
    return c

# Okounkov duality: varpi(J#_tau) = e_tau J#_{tau'}
for tau in parts_upto(NMAX):
    e = sig(ufac(tau)*jnorm(tau))/(ufac(tau.conjugate())*jnorm(tau.conjugate()))
    c = ratio_const(varpi(Js[tau]), Js[tau.conjugate()])
    check(c is not None and c == e, "duality J# %s (c=%s, e=%s)" % (tau, c, e))
    check(is_laurent(e) and is_laurent(1/e), "e_tau unit %s" % tau)
    c2 = ratio_const(varpi(Jp[tau]), Jp[tau.conjugate()])
    check(c2 == e, "duality J %s" % tau)
print("Okounkov duality checked")

def zee(r): return r.centralizer_size()
def wq(r): return zee(r)*prod([(1 - q**i)/(1 - t**i) for i in r], K(1))

# J_lam in A' (w_rho [p_rho] J_lam Laurent) and in A ([p_rho]J / prod(1-t^rho_i) Laurent)
for lam in parts_upto(NMAX):
    for r, c in Jp[lam].items():
        check(is_laurent(c*wq(r)), "J in A' %s %s" % (lam, r))
        check(is_laurent(c/prod([(1 - t**i) for i in r], K(1))), "J in A %s %s" % (lam, r))
print("J in A' and A checked")

# shifted LR coefficients d^lam_{mu tau} for |lam| <= NMAX
def dcoef(mu, tau, lam):
    G = mul(Js[mu], Js[tau])
    d = {}
    for n in range(lam.size()+1):
        for nu in parts(n):
            s = ev(G, nu) - sum([d[k]*ev(Js[k], nu) for k in d if k.size() < n], K(0))
            d[nu] = s/ev(Js[nu], nu)
    return d[lam]

def Psi(lam, mu, m):
    out = {}
    for tau in parts(m):
        coef = jnorm(lam)*dcoef(mu, tau, lam)/jnorm(tau)
        for r, c in Jp[tau].items():
            out[r] = out.get(r, K(0)) + coef*c
    return {r: c for r, c in out.items() if c != 0}

ncase = 0
for N in range(1, NMAX+1):
    for lam in parts(N):
        for mu in parts_upto(N):
            if mu.size() == 0: continue
            for m in range(0, N+1):
                P1 = Psi(lam, mu, m)
                if not P1: continue
                ncase += 1
                check(all(is_laurent(c) for c in P1.values()), "Prop7 Laurent %s %s %d" % (lam, mu, m))
                check(all(is_laurent(c*wq(r)) for r, c in P1.items()), "RouteD A' %s %s %d" % (lam, mu, m))
                check(all(is_laurent(c/prod([(1 - t**i) for i in r], K(1))) for r, c in P1.items()),
                      "Psi in A %s %s %d" % (lam, mu, m))
                P2 = Psi(lam.conjugate(), mu.conjugate(), m)
                c = ratio_const(varpi(P2), P1)
                check(c is not None and is_laurent(c) and is_laurent(1/c),
                      "varpi(Psi_{lam'/mu'}) = unit Psi_{lam/mu}: %s %s %d c=%s" % (lam, mu, m, c))
print("Psi cases with nonzero Psi:", ncase)

# negative control: a wrong gamma must break the J# duality
def varpi_bad(F): return {k: sig(c)*prod([(1 - t**k0)/(1 - q**k0) for k0 in k], K(1)) for k, c in F.items()}
bad = sum(1 for tau in parts_upto(NMAX) if tau.size() >= 2 and
          ratio_const(varpi_bad(Js[tau]), Js[tau.conjugate()]) is None)
print("negative control (wrong gamma breaks duality) in", bad, "cases")
print("FAILURES:", fails)
sys.exit(1 if fails else 0)
