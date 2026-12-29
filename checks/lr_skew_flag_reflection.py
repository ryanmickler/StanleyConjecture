"""Check skew-flag reflection. Run python3 -B checks/lr_skew_flag_reflection.py 9.

Enumerate coordinate flags for every feasible term of the transposed
Jacobi--Trudi determinant through the indicated output size. Include
zero strip sizes. Independently test the noncoordinate graph fibres
of the reflection over F_2 on every two-step shape through size seven.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from sys import argv


@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(1,min(cap,n)+1) for p in parts(n-i,i))


def determinant(nu):
    def extend(unused, d, sign):
        if not unused:
            yield d,sign
        for r,j in enumerate(unused):
            a = nu[j]-j+len(d)
            if a>=0:
                yield from extend(unused[:r]+unused[r+1:],d+(a,),sign*(-1)**r)
    return dict(extend(tuple(range(len(nu))),(),1))


def cells(mu,lam):
    return [(i,j) for i,b in enumerate(lam)
            for j in range(b-1,(mu[i] if i<len(mu) else 0)-1,-1)]


def words(shape,content):
    below = [shape.index((i-1,j)) if (i-1,j) in shape else -1 for i,j in shape]
    left = list(content)
    w = []
    def fill(p):
        if p==len(shape):
            yield tuple(w)
            return
        low = w[below[p]]+1 if below[p]>=0 else 0
        high = w[-1] if p and shape[p-1][0]==shape[p][0] else len(left)-1
        for a in range(low,high+1):
            if left[a]:
                left[a] -= 1
                w.append(a)
                yield from fill(p+1)
                w.pop()
                left[a] += 1
    yield from fill(0)


def defect(w):
    seen = Counter()
    for p,a in enumerate(w):
        seen[a] += 1
        if a and seen[a]>seen[a-1]:
            return p,a-1
    return None


def reflect(shape,w):
    p,i = defect(w)
    columns = defaultdict(list)
    for j,(_,c) in enumerate(shape):
        if w[j] in (i,i+1):
            columns[c].append(j)
    free = defaultdict(list)
    for indices in columns.values():
        if len(indices)==2:
            assert not (indices[0]<=p<indices[1])
        else:
            j, = indices
            if j>p:
                free[shape[j][0]].append(j)
    v = list(w)
    for row in free.values():
        for j,h in zip(row,reversed(row)):
            v[j] = 2*i+1-w[h]
    return tuple(v)


def examples(size):
    for n in range(1,size+1):
        for lam in parts(n,n):
            for k in range(1,n+1):
                for mu in parts(n-k,n):
                    if len(mu)<=len(lam) and all(a<=b for a,b in zip(mu,lam)):
                        yield mu,lam,k


def coordinate(size):
    counts = Counter()
    for mu,lam,k in examples(size):
        shape = cells(mu,lam)
        for nu in parts(k,k):
            signs = {w:s for d,s in determinant(nu).items() for w in words(shape,d)}
            good = []
            for w,s in signs.items():
                if defect(w) is None:
                    assert s==1 and tuple(w.count(i) for i in range(len(nu)))==nu
                    good.append(w)
                else:
                    v = reflect(shape,w)
                    assert signs[v]==-s and defect(v)==defect(w) and reflect(shape,v)==w
            if (mu,nu,lam)==((2,1),(2,1),(3,2,1)):
                print('Petersen',sorted((''.join(str(i+1) for i in w),s) for w,s in signs.items()))
                assert set(good)=={(0,0,1),(0,1,0)}
            assert sum(signs.values())==len(good)
            counts.update(triples=1,flags=len(signs),ballot=len(good))
    print('coordinate',size,dict(counts),flush=True)


@cache
def spaces(n):
    """Subspaces of F_2^n, with last nonzero index as pivot."""
    out = []
    for d in range(n+1):
        for piv in combinations(range(n),d):
            free = [(i,j) for i,p in enumerate(piv) for j in range(p) if j not in piv]
            for bits in product((0,1),repeat=len(free)):
                basis = [1<<p for p in piv]
                for (i,j),b in zip(free,bits):
                    basis[i] |= b<<j
                space = [0]
                for a in basis:
                    space += [v^a for v in space]
                out.append((piv,tuple(basis),frozenset(space)))
    return out


def fibres(bound):
    counts = Counter()
    for mu,lam,k in examples(bound):
        shape = cells(mu,lam)
        cols = Counter(j for _,j in shape)
        if max(cols.values())>2:
            continue
        single = [c for c in shape if cols[c[1]]==1]
        n = len(single)
        if not n:
            continue
        arrows = [(a,single.index((i,j+1))) for a,(i,j) in enumerate(single) if (i,j+1) in single]
        def x(v):
            return sum((v>>a&1)<<b for a,b in arrows)
        groups = Counter()
        for piv,basis,H in spaces(n):
            if any(x(v) not in H for v in basis):
                continue
            w = tuple(int(single.index(c) in piv) if c in single else
                      int((c[0]-1,c[1]) in shape) for c in shape)
            if not defect(w):
                continue
            p,_ = defect(w)
            cut = single.index(shape[p])+1
            U = frozenset(v for v in H if v<1<<cut)
            B = frozenset(v>>cut for v in H)
            groups[cut,U,B] += 1
        for (cut,U,B),num in groups.items():
            assert num & (num-1)==0
            rows = [i for i,_ in single[cut:]]
            rev = [rows.index(i)+rows.count(i)-1-(j-rows.index(i)) for j,i in enumerate(rows)]
            dual = frozenset(v for v in range(1<<len(rows))
                             if all(sum((v>>a&1)*(b>>r&1) for a,r in enumerate(rev))%2==0 for b in B))
            partner = groups[cut,U,dual]
            assert len(dual)*len(B)==1<<len(rows)
            if len(U)!=2**sum(1<<j in U for j in range(cut)):
                counts.update(mixed=1,missing=int(not partner))
                continue
            assert partner>0, (mu,lam,single,cut,U,B,dual,rows,rev)
            counts.update(fibres=1,points=num,unequal=int(num!=partner))
    print('F2',bound,dict(counts))


if __name__=='__main__':
    bound = int(argv[1])
    coordinate(bound)
    fibres(min(bound,7))
