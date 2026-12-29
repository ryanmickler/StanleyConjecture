"""Run python3 -B checks/lr_flag_pushforward.py 6. Uses exact arithmetic."""
from collections import Counter
from functools import cache
from math import factorial, prod
from sys import argv
from lr_union_axis import geometric
from lr_skew_flag_reflection import cells, parts, determinant, defect, words


def boxes(shape):
    for i,j in cells((),shape):
        yield shape[i]-j-1, sum(r>j for r in shape[i+1:])


@cache
def hook(shape):
    return prod(a+l+1 for a,l in boxes(shape))


@cache
def edges(mu,lam):
    if any(r>(lam[i] if i<len(lam) else 0) for i,r in enumerate(mu)):
        return 0
    if any(r>(mu[i] if i<len(mu) else 0) for i,r in enumerate(lam[1:])):
        return 0
    doubled = tuple(x for i,r in enumerate(lam)
                    for x in (r,mu[i] if i<len(mu) else 0) if x)
    # x,z weights (2,-1), then remove the double cover.
    e = prod(2*(a+1)+l if l%2==0 else -2*a-l-1 for a,l in boxes(doubled))
    e,rem = divmod(e,2**sum(doubled))
    assert not rem and e==(-1)**sum(mu)*hook(mu)*hook(lam)
    return e


@cache
def shapes(n):
    return parts(n,n)


@cache
def chain(mu,lam,d):
    if not d:
        return int(mu==lam)
    return sum(chain(r,lam,d[1:]) for r in shapes(sum(mu)+d[0]) if edges(mu,r))


@cache
def binary(d,c):
    if not c:
        return int(not any(d))
    from itertools import combinations
    return sum(binary(tuple(x-(i in subset) for i,x in enumerate(d)),c[1:])
               for subset in combinations([i for i,x in enumerate(d) if x],c[0]))


def check(bound):
    stats=Counter()
    for n in range(bound+1):
        for k in range(n+1):
            for mu in shapes(n-k):
                for lam in shapes(n):
                    coeff={}
                    for nu in shapes(k):
                        f=geometric(mu,nu,lam)
                        moment=sum(c*i**(2*n) for i,c in f.items())/factorial(2*n) if f else 0
                        value=(-1)**n*moment/(hook(mu)*hook(nu)*hook(lam)) if f else 0
                        assert value==int(value)
                        coeff[nu]=int(value)
                        stats['triples']+=1
                    for d in shapes(k):
                        count=chain(mu,lam,d)
                        assert count==sum(v*chain((),nu,d) for nu,v in coeff.items())
                        stats['pushforwards']+=1
                        signsum=sum(s*chain(mu,lam,w) for w,s in determinant(d).items())
                        contained=all(i<len(lam) and r<=lam[i] for i,r in enumerate(mu))
                        ballot=sum(defect(w) is None for w in words(cells(mu,lam),d)) if contained else 0
                        assert signsum==coeff[d]==ballot
        for c in shapes(n):
            for nu in shapes(n):
                alt=sum(s*binary(w,c) for w,s in determinant(nu).items())
                transpose=tuple(sum(r>j for r in nu) for j in range(nu[0] if nu else 0))
                assert alt==chain((),transpose,c)
                stats['axis_pairs']+=1
    print(dict(stats), 'horizontal pairs',sum(bool(edges(mu,lam)) for n in range(bound+1)
          for lam in shapes(n) for a in range(n+1) for mu in shapes(a)))
    assert binary((1,1),(1,1))==2 and binary((1,1),(2,))==1
    print('two boxes at (2):',2*(-1)*(-2),'+',(-1)*2,'=',2)


if __name__=='__main__':
    check(int(argv[1]))
