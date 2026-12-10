import itertools
F = FractionField(QQ['alpha']); a = F.gen()
Sym = SymmetricFunctions(F); J = Sym.jack(t=a).J(); p = Sym.p()
def form(f,g):
    f=p(f); g=p(g)
    return sum(c*g.coefficient(m)*m.centralizer_size()*a**len(m) for m,c in f)
def cells(P): return [(i,j) for i in range(len(P)) for j in range(P[i])]
def arm(P,s): return P[s[0]]-s[1]-1
def leg(P,s):
    Pc=Partition(P).conjugate(); return Pc[s[1]]-s[0]-1
def U(P,s): return leg(P,s)+(arm(P,s)+1)*a
def L(P,s): return leg(P,s)+1+arm(P,s)*a
mu,nu,lam=[2],[2],[2,2]
g = form(J[mu]*J[nu],J[lam])/form(J[lam],J[lam])
print("g_T =", g.factor())
top=[(mu,s) for s in cells(mu)]+[(nu,s) for s in cells(nu)]; bl=cells(lam)
for st in itertools.product([0,1],repeat=len(top)):
  for sl in itertools.product([0,1],repeat=len(bl)):
    num=prod((U(P,s),L(P,s))[st[i]] for i,(P,s) in enumerate(top))
    den=prod((U(lam,s),L(lam,s))[sl[i]] for i,s in enumerate(bl))
    if num/den==g:
      w=sum(st)-sum(sl)
      print("mu,nu states (0=U,1=L):",st," lam states:",sl," weight:",w," num:",num.factor()," den:",den.factor())
