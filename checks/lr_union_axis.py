"""Anti-diagonal union identity. Run python3 -B checks/lr_union_axis.py 6.

Construct ordered fibres by the alternating pairing in Haiman (2001),
equations (40)-(43). Compare the two Koszul factors, fixed flags and
the full Laurent identity. Independently use the Plucker cone at 21,21;321.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import factorial, prod
from sys import argv
from lr_skew_flag_reflection import cells, defect, determinant, parts, words


def clean(f):
    return {m:c for m,c in f.items() if c}


def mul(f,g):
    p = Counter()
    for i,x in f.items():
        for j,y in g.items():
            p[i+j] += x*y
    return clean(p)


def times(*polys):
    p = {0:1}
    for f in polys:
        p = mul(p,f)
    return p


def rev(f):
    return {-i:c for i,c in f.items()}


def perm(cycles):
    start = 0
    result = []
    for d in cycles:
        result.extend(range(start+1,start+d))
        result.append(start)
        start += d
    return result


def signed(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])


@cache
def centralizer(cycles):
    return prod(d**m*factorial(m) for d,m in Counter(cycles).items())


@cache
def hooks(shape):
    return times({-sum(i*a for i,a in enumerate(shape)):1},
                 *({0:1,shape[i]-j+sum(a>j for a in shape[i+1:]): -1}
                   for i,j in cells((),shape)))


def subtract(v,pivot,scale):
    for j,a in pivot.items():
        x = v.get(j,0)-scale*a
        if x:
            v[j] = x
        else:
            v.pop(j,None)


def ordered(shape):
    """Rows of the multiplication-to-top-wedge map, without any Schur data."""
    diagram = cells((),shape)
    n = sum(shape)
    split = [[((i,j),(a-i,b-j)) for i in range(a+1) for j in range(b+1)]
             for a,b in diagram]
    rows = defaultdict(dict)
    for order in permutations(range(n)):
        s = signed(order)
        for choice in product(*(split[i] for i in order)):
            u,v = zip(*choice) if choice else ((),())
            rows[u][v] = s
    basis = {}
    for u,vec in rows.items():
        v = vec.copy()
        while v and min(v) in basis:
            j = min(v)
            subtract(v,basis[j][0],v[j])
        if v:
            j = min(v)
            c = v[j]
            basis[j] = ({k:Fraction(a,c) for k,a in v.items()},u,c)
    assert len(basis)==factorial(n)
    # Each echelon vector is a linear combination of original rows.
    # Under a label permutation of the COLUMN indices, the image picks
    # up sign from the top exterior power. Work within each bidegree.
    for cycles in parts(n,n):
        pi = perm(cycles)
        trace = Counter()
        for j,(vec,u,_) in basis.items():
            v = {tuple(k[i] for i in pi):a for k,a in vec.items()}
            while v:
                col = min(v)
                pivot = basis[col][0]
                if col==j:
                    trace[sum(b-a for a,b in u)] += signed(pi)*v[col]
                subtract(v,pivot,v[col])
        assert all(c.denominator==1 for c in trace.values())
        yield cycles,{m:int(c) for m,c in trace.items() if c}


@cache
def assignments(d,cycles):
    if not cycles:
        return int(not any(d))
    return sum(assignments(d[:i]+(a-cycles[0],)+d[i+1:],cycles[1:])
               for i,a in enumerate(d) if a>=cycles[0])


@cache
def axis(shape):
    result = {}
    for cycles,f in ordered(shape):
        koszul = times(f,*({0:1,d:-1} for d in cycles))
        char = sum(s*assignments(d,cycles) for d,s in determinant(shape).items())
        assert koszul==clean({m:c*char for m,c in hooks(shape).items()})
        result[cycles] = koszul
    return result


def geometric(mu,nu,lam):
    total = Counter()
    for a,u in axis(mu).items():
        for b,v in axis(nu).items():
            out = axis(lam)[tuple(sorted(a+b,reverse=True))]
            for i,c in times(rev(u),rev(v),out).items():
                total[i] += Fraction(c,centralizer(a)*centralizer(b))
    return clean(total)


def check(bound):
    counts = Counter()
    for n in range(bound+1):
        for lam in parts(n,n):
            counts.update(shapes=1,traces=len(axis(lam)))
            for a in range(n+1):
                for mu,nu in product(parts(a,a),parts(n-a,n-a)):
                    f = geometric(mu,nu,lam)
                    allowed = len(mu)<=len(lam) and all(i<=j for i,j in zip(mu,lam))
                    ballot = sum(defect(w) is None for w in words(cells(mu,lam),nu)) if allowed else 0
                    expected = times(rev(hooks(mu)),rev(hooks(nu)),hooks(lam),{0:ballot})
                    assert f==expected,(mu,nu,lam)
                    counts.update(triples=1,nonzero=int(bool(f)))
        print(n,dict(counts),flush=True)


def petersen():
    from check_flow_tangent_cone import grassmann, euler, Q, U, times as multiply, check_straightening
    check_straightening()
    f = Counter()
    for (a,b,i,j,k),c in multiply(grassmann(),euler(Q),euler(U)).items():
        f[a-b-2*i+2*k] += c
    assert clean(f)==geometric((2,1),(2,1),(3,2,1))
    moments = [sum(c*i**m for i,c in f.items()) for m in range(13)]
    assert not any(moments[:-1]) and moments[-1]==810*factorial(12)
    print('Petersen',len(clean(f)),'terms, multidegree 810')


if __name__=='__main__':
    check(int(argv[1]))
    petersen()
