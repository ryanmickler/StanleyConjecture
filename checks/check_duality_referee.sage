# Referee check of external_results_plan.md section 6, written independently. Exact arithmetic over Q(q,t).
# Evidence, not a proof. Run: /usr/local/bin/sage check_duality_referee.sage [N], default N = 3 (0 failures,
# 49 nonzero Psi triples, 6 December 2026).
import sys, itertools
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3
R0.<q,t> = QQ[]
K = R0.fraction_field(); q = K(q); t = K(t)
Sym = SymmetricFunctions(K); p = Sym.p(); Jb = Sym.macdonald(q=q, t=t).J()

def laurent(x):
    x = K(x); d = x.denominator()
    return d.number_of_terms() == 1
def sig(x):
    x = K(x); return x.subs(q=1/t, t=1/q) if False else K(x.numerator()(1/t,1/q))/K(x.denominator()(1/t,1/q))
def parts(n): return [Partition(l) for l in Partitions(n)]
def allparts(n): return [la for k in range(n+1) for la in parts(k)]
def npart(la): return sum(i*la[i] for i in range(len(la)))
def u(la): return (-1)**la.size() * q**npart(la.conjugate()) * t**(-2*npart(la))
def jnorm(la):
    r = K(1); lc = la.conjugate()
    for i in range(len(la)):
        for j in range(la[i]):
            a = la[i]-j-1; l = lc[j]-i-1
            r *= (1 - q**(a+1)*t**l)*(1 - q**a*t**(l+1))
    return r
def pcirc(k, la):  # p°_k(q^la), rows from 0
    return sum(t**(-k*i)*(q**(k*la[i]) - 1) for i in range(len(la)))
def ev(F, la):  # F: dict partition -> coeff in basis P°_rho
    return sum(c*prod(pcirc(k, la) for k in rho) for rho, c in F.items())
def gam(k): return (1 - t**(-k))/(1 - q**k)
def varpi(F): return {rho: sig(c)*prod(gam(k) for k in rho) for rho, c in F.items()}
def w(rho): return rho.centralizer_size()*prod((1-q**k)/(1-t**k) for k in rho)

# J#_tau by interpolation with normalization u_tau j_tau (no use of K1)
Js = {}
for tau in allparts(N):
    n = tau.size(); basis = allparts(n); pts = allparts(n)
    M = matrix(K, [[prod(pcirc(k, la) for k in rho) for rho in basis] for la in pts])
    rhs = vector(K, [u(tau)*jnorm(tau) if la == tau else 0 for la in pts])
    sol = M.solve_right(rhs)
    Js[tau] = {basis[i]: sol[i] for i in range(len(basis)) if sol[i] != 0}
fails = 0
def check(c, msg):
    global fails
    if not c: fails += 1; print("FAIL", msg)
def Jp(tau):
    f = p(Jb[tau]); return {Partition(rho): K(c) for rho, c in f.monomial_coefficients().items()}
for tau in allparts(N):
    top = {rho: c for rho, c in Js[tau].items() if rho.size() == tau.size()}
    check(top == Jp(tau), "K1 %s" % tau)
    check(all(laurent(c) for c in Js[tau].values()), "J# Laurent %s" % tau)
print("K1 checked")
# Step 1 on random-ish F: products of p°
for kap in allparts(N):
    for F in [Js[tau] for tau in allparts(N)]:
        check(ev(varpi(F), kap) == sig(ev(F, kap.conjugate())), "Step1 %s" % kap)
print("Step 1 checked")
# Step 2, 3, 4
def e(tau): return sig(u(tau)*jnorm(tau))/(u(tau.conjugate())*jnorm(tau.conjugate()))
for tau in allparts(N):
    tc = tau.conjugate(); et = e(tau)
    check(et == q**(-npart(tau)-tau.size())*t**(-npart(tc)-tau.size()), "e closed form %s" % tau)
    vt = varpi(Js[tau])
    check(vt == {rho: et*c for rho, c in Js[tc].items()}, "Step2 %s" % tau)
    check(sig(jnorm(tau)) == q**(-2*npart(tau)-tau.size())*t**(-2*npart(tc)-tau.size())*jnorm(tc), "Step3 %s" % tau)
    check(varpi(Jp(tau)) == {rho: et*c for rho, c in Jp(tc).items()}, "Step4 %s" % tau)
print("Steps 2-4 checked")
# shifted LR coefficients d^kap_{mu nu} for |kap| <= N via evaluations
def mulF(F, G):
    H = {}
    for a, x in F.items():
        for b, y in G.items():
            c = Partition(sorted(list(a)+list(b), reverse=True)); H[c] = H.get(c, 0) + x*y
    return H
pts = allparts(N)
E = matrix(K, [[ev(Js[kap], nu) for kap in pts] for nu in pts])
d = {}
for mu in pts:
    for nu in pts:
        vals = vector(K, [ev(Js[mu], la)*ev(Js[nu], la) for la in pts])
        sol = E.solve_right(vals)
        for i, kap in enumerate(pts): d[(kap, mu, nu)] = sol[i]
def Psi(lam, mu, m):
    out = {}
    for tau in parts(m):
        coef = jnorm(lam)*d[(lam, mu, tau)]/jnorm(tau)
        for rho, c in Jp(tau).items(): out[rho] = out.get(rho, 0) + coef*c
    return {r: c for r, c in out.items() if c != 0}
nz = 0
for lam in pts:
    for mu in pts:
        for m in range(0, lam.size()+1):
            P1 = Psi(lam, mu, m)
            if P1: nz += 1
            check(all(laurent(c) for c in P1.values()), "Prop7 %s %s %s" % (lam, mu, m))
            check(all(laurent(c*w(r)) for r, c in P1.items()), "dual %s %s %s" % (lam, mu, m))
            # Step 6 identity: <Psi, p_rho> = u^-1 F_rho(q^lam)
            for rho in parts(m):
                # sh(p_rho) = sum a_tau J#_tau
                pr = p[list(rho)]; a = {}
                for tau in parts(m):
                    a[tau] = K(Jb(pr).coefficient(tau)) if True else 0
                b = sum(a[tau]*d[(lam, mu, tau)] for tau in parts(m))
                lhs = P1.get(rho, 0)*w(rho)
                check(lhs == jnorm(lam)*b, "Step6 %s %s %s" % (lam, mu, rho))
            # Step 8
            lc, mc = lam.conjugate(), mu.conjugate()
            P2 = varpi(Psi(lc, mc, m))
            c8 = sig(jnorm(lc))*e(mc)/(e(lc)*jnorm(lam))*(q*t)**(-m)
            check(P2 == {r: c8*v for r, v in P1.items()}, "Step8 %s %s %s" % (lam, mu, m))
            check(laurent(c8) and laurent(1/c8), "c8 unit")
print("nonzero Psi:", nz)
# small explicit values
for tau in allparts(2): print(tau, Js[tau])
print("fails:", fails)
