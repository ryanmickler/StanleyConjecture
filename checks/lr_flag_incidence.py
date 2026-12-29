"""Run python3 -B checks/lr_flag_incidence.py 10. No external dependencies."""
from collections import Counter
from itertools import combinations, product
from sys import argv
from lr_skew_flag_reflection import cells, examples, parts, words, defect
from lr_petersen_projection import planes, project


def subspaces(q, k):
    for piv in combinations(range(4), k):
        free = [(i,j) for i,p in enumerate(piv) for j in range(p) if j not in piv]
        for vals in product(range(q), repeat=len(free)):
            basis = [[int(i==p) for i in range(4)] for p in piv]
            for (i,j),v in zip(free, vals):
                basis[i][j] = v
            yield piv, frozenset(tuple(sum(c*x for c,x in zip(a,row)) % q
                                       for row in zip(*basis))
                                 for a in product(range(q), repeat=k))


def check_split(q):
    b = (0,0,1,0)
    lines = list(subspaces(q,1))
    found = Counter()
    for p,d in subspaces(q,2):
        if b not in d:
            continue
        for r,l in lines:
            if not l <= d or any(x[1] for x in l):
                continue
            if b not in l and any(x[1] for x in d):
                continue
            word = tuple(int(i in p)+int(i in r) for i in range(4))
            if defect(word) is not None:
                continue
            first = all(x[1]==0 for x in d)
            second = all(x[3]==0 for x in d)
            assert first != second
            assert first == (word==(0,0,1,2))
            found[word] += 1
    assert found == {(0,0,1,2):q*q,(0,1,2,0):q}
    counts = Counter(project(m,q) for m in planes(q))
    counts.pop(None)
    assert len(counts)==sum(found.values()) and set(counts.values())=={q**7}
    print(q, 'split', dict(found), 'per fibre', q**7)


def hook_words(shape,a):
    boxes = set(shape)
    if any(all((i+r,j+c) in boxes for r,c in ((0,1),(1,0),(1,1))) for i,j in shape):
        return
    forced = {k for k,(i,j) in enumerate(shape) if (i,j+1) in boxes}
    starts = [k for k,(i,j) in enumerate(shape) if (i,j+1) not in boxes
              and (i-1,j) not in boxes]
    assert starts[0]==0
    if a<len(forced):
        return
    for choice in combinations(starts[1:],a-len(forced)):
        ones = forced | {0,*choice}
        rest = iter(range(1,len(shape)))
        yield tuple(0 if k in ones else next(rest) for k in range(len(shape)))


def check(size):
    stats = Counter()
    for mu,lam,n in examples(size):
        shape = cells(mu,lam)
        corners = len({i for i,j in shape})==len({j for i,j in shape})==n
        for a in range(n):
            nu = (a+1,)+(1,)*(n-1-a)
            actual = {w for w in words(shape,nu) if defect(w) is None}
            assert set(hook_words(shape,a))==actual
            stats.update(hooks=1,hook_flags=len(actual))
        if corners:
            for nu in parts(n,n):
                stats.update(corner_triples=1)
                for w in words(shape,nu):
                    if defect(w) is not None:
                        continue
                    rows = [[i for i,x in enumerate(w) if x==a] for a in range(len(nu))]
                    y = {i:j for u,v in zip(rows,rows[1:]) for i,j in zip(u,v)}
                    image = set(range(n))
                    for a in range(len(nu)):
                        image = {y[i] for i in image if i in y}
                        assert image == {i for i,x in enumerate(w) if x>a}
                    stats.update(corner_flags=1)
    print(dict(stats))


if __name__=='__main__':
    check_split(2)
    check_split(3)
    check(int(argv[1]))
