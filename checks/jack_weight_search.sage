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
found=[]; checked=0
for n in range(2,6):
  for k in range(1,n):
    for mu in Partitions(k):
      for nu in Partitions(n-k):
        if list(nu) > list(mu) and len(nu)==len(mu): pass
        for lam in Partitions(n):
          jl = form(J[lam],J[lam])
          g = form(J[mu]*J[nu],J[lam])/jl
          if g == 0: continue
          checked+=1
          bm=[(mu,s) for s in cells(mu)]; bn=[(nu,s) for s in cells(nu)]; bl=[(lam,s) for s in cells(lam)]
          top=bm+bn
          tvals=[(U(P,s),L(P,s)) for P,s in top]; lvals=[(U(lam,s),L(lam,s)) for _,s in bl]
          for st in itertools.product([0,1],repeat=len(top)):
            num=prod(tvals[i][st[i]] for i in range(len(top)))
            nL_top=sum(st)  # 1 = L
            for sl in itertools.product([0,1],repeat=len(bl)):
              den=prod(lvals[i][sl[i]] for i in range(len(bl)))
              if num/den == g:
                w = nL_top - sum(sl)
                if w != 0:
                  found.append((list(mu),list(nu),list(lam),w))
print("triples with g != 0 checked:", checked)
print("value matches with nonzero weight:", len(found))
for f in found[:20]: print(f)
