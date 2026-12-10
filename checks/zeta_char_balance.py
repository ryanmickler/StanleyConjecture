# Exact check of the character identity `CharBalance` (ZetaClass.lean) at L-shaped triples.
# Characters are dicts (a,b) -> int for u^a v^b. Conventions of ZetaLink.lean / UnionGerm.lean.
from collections import Counter
from itertools import product
def parts(n, mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for p in parts(n-a,a): yield (a,)+p
def cells(p): return [(r,c) for r,l in enumerate(p) for c in range(l)]
def rowLen(p,r): return p[r] if r<len(p) else 0
def colLen(p,c): return sum(1 for l in p if l>c)
def add(*chs):
    out=Counter()
    for ch in chs:
        for k,v in ch.items(): out[k]+=v
    return Counter({k:v for k,v in out.items() if v!=0})
def neg(ch): return Counter({k:-v for k,v in ch.items()})
def mul(a,b):
    out=Counter()
    for (k1,v1),(k2,v2) in product(a.items(),b.items()):
        out[(k1[0]+k2[0],k1[1]+k2[1])]+=v1*v2
    return Counter({k:v for k,v in out.items() if v!=0})
def ex(a,b): return Counter({(a,b):1})
def conj(ch): return Counter({(-k[0],-k[1]):v for k,v in ch.items()})
def qChar(S): return add(*[ex(c,r) for (r,c) in S]) if S else Counter()
def tanChar(p):
    out=Counter()
    for (r,c) in cells(p):
        arm=rowLen(p,r)-c-1; leg=colLen(p,c)-r-1
        out[(arm+1,-leg)]+=1; out[(-arm,leg+1)]+=1
    return out
one=ex(0,0); u=ex(1,0); v=ex(0,1)
def check(mu,lam,k):
    W=[b for b in cells(lam) if b not in set(cells(mu))]
    cols=sorted(set(c for (r,c) in W)); n=len(cols)
    F=[(colLen(mu,c),c) for c in cols]; L=[(colLen(lam,c)-1,c) for c in cols]
    QW=qChar(W); Qmu=qChar(cells(mu)); nu=(2,)+(1,)*k
    omu=add(one,neg(u)); omv=add(one,neg(v))
    lhs=add(tanChar(mu),tanChar(nu),tanChar(lam),mul(QW,conj(QW)))
    chL=add(tanChar(mu),mul(add(one,neg(mul(mul(omu,omv),Qmu))),conj(QW)))
    chS=add(v,*[ex(1,-(i-1)) for i in range(1,k+1)])
    # stripCol i = cols in decreasing order
    sc=cols[::-1]
    tt=lambda i,j:(sc[j]-sc[i]+1, colLen(mu,sc[j])-colLen(lam,sc[i])+1)
    hp=(1,1-(k+2))
    chY=add(ex(hp[0]+1,hp[1]+1),ex(-hp[0],-hp[1]),
            *[ex(*tt(i,j)) for i in range(n) for j in range(n)],
            *[ex(1-tt(i,j)[0],1-tt(i,j)[1]) for i in range(n) for j in range(n)])
    chLp=mul(v,add(mul(QW,conj(QW)),neg(mul(qChar(L),conj(qChar(F))))))
    fE=add(u,*[ex(0,j) for j in range(1,k+1)],tanChar(mu),mul(mul(u,v),QW),
           neg(mul(mul(mul(omu,omv),QW),conj(Qmu))),mul(mul(u,omv),mul(QW,conj(QW))),
           neg(mul(mul(u,qChar(F)),conj(qChar(L)))))
    rhs=add(chL,chS,chY,chLp,fE)
    return lhs==rhs
cnt=0; bad=0
for N in range(6,13):
    for lam in parts(N):
        for m in range(1,N-2):
            for mu in parts(m):
                if len(mu)>len(lam) or any(mu[i]>lam[i] for i in range(len(mu))): continue
                if any(lam[r]-rowLen(mu,r)>1 for r in range(len(lam))): continue
                W=[b for b in cells(lam) if b not in set(cells(mu))]
                if len(set(c for (r,c) in W))<3: continue
                k=N-m-2
                if k<0: continue
                cnt+=1
                if not check(mu,lam,k): bad+=1; print("FAIL",mu,lam,k)
print("L-shaped triples checked:",cnt,"failures:",bad)
