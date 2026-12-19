"""Compare the twisted flow numerator with a direct tangent-cone calculation.

Run sage -python -B checks/check_flow_component_twists.py from the repo root.
Inputs are the five triples at the bottom, including (2,2) and (2,2,1).
The ambient identities and the corrected endpoint identities must hold
exactly. Keeping the original endpoint fails for the two horizontal dominoes.
The cone computation uses the local models cited in the accompanying note.
All weights are Laurent monomials, u=t^-1. The last component has twist 1.
See notes/geometric_symmetries/component_twists/formalization.md for the derivation.
"""
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import comb
from sage.all import ZZ, LaurentPolynomialRing, prod
from check_flow_tangent_cone import TRIPLES, leq, check_straightening, square_flows

L = LaurentPolynomialRing(ZZ, names=('q','u','w','v'))
q,u,w,v = L.gens()
beta = q*u
z = beta**-1
eta = 1-z
den = 2*eta**2*(1+z)


def euler(weights):
    return prod((1-x for x in weights), L.one())


@cache
def masks(n):
    out = Counter()
    for bits in product(range(2), repeat=n*n):
        r = tuple(sum(bits[i*n:i*n+n]) for i in range(n))
        c = tuple(sum(bits[i::n]) for i in range(n))
        out[r,c] += 1
    return out


@cache
def splits(a):
    # Amount assigned to the first vertex and number of positive edges.
    out = Counter()
    for b in product(*(range(i+1) for i in a)):
        out[sum(b), sum((j>0)+(j<i) for i,j in zip(a,b))] += 1
    return out


@cache
def through(m,r,c):
    # First input (3,1^(m-1)). 8ee4644, §2, (3) applied to tau=(2).
    n = len(r)
    t = u**-1
    common = prod(t**i-1 for i in range(1,m))*(q**2-1)*(q-1)
    f2,f1,f0 = q**2*t**m-1, 1-q*t**(m+1), t**(m+2)-1
    # fd31fdf §1 (1), multiplied by den. Block sizes 2 and 1.
    block2 = [0,0,0]
    block2[0] = 2*z**(2*n-1) - 2*(1+z)*z**(n-1) + 2
    block2[1] = 2-(1+z)*z**(n-1)
    block2[2] = 2
    block1 = [2*eta*(1+z)*(1-z**n), 2*eta*(1+z)]
    out = Counter()
    for (d,h),a in splits(r).items():
        for (b,g),l in splits(c).items():
            if b>=d:
                out[int(b>0),int(sum(r)>d),h+g,b-d] += a*l
    total = L.zero()
    for (first,second,used,j),mult in out.items():
        coeff = f2*beta**(2*n-3)*block2[first+second]
        if not second:
            coeff += f1*beta**(n-1)*block1[first]
            if not first:
                coeff += den*f0
        total += mult*coeff*eta**used*(-eta*z**(j-1) if j else 1)
    return common*total


@cache
def margin(m,r,c):
    total = L.zero()
    for (a,b),mult in masks(len(r)).items():
        x = tuple(i-j for i,j in zip(r,a))
        if min(x)<0:
            continue
        y = tuple(i-j for i,j in zip(c,b))
        if min(y)>=0:
            total += (-1)**sum(a)*mult*through(m,tuple(sorted(x)),tuple(sorted(y)))
    return total


def flows(m,weights):
    # All columns have height 1, hence M_ij=q*weights[i]/weights[j].
    out = L.zero()
    for r,c in masks(len(weights)):
        a = margin(m,tuple(sorted(r)),tuple(sorted(c)))
        out += a*q**sum(r)*prod(x**(i-j) for x,i,j in zip(weights,r,c))
    return out


@cache
def plucker(starts,ends):
    # Plucker coordinates after transposition, from the two pivots
    # and the nine entries of each matrix in hook_resolution.md §1,5.
    pivot = u**2/q**2
    def char(x):
        return pivot*prod(u*starts[i]/pivot for i in range(3) if i+3 in x)/prod(
            ends[i] for i in range(3) if i not in x)
    weights = {x:L(char(x)) for x in TRIPLES}
    assert weights[3,4,5] == q**3/u
    @cache
    def chains(rest):
        if not rest:
            return L.one()
        x,*tail = rest
        good = tuple(y for y in tail if leq(x,y))
        return ((1-weights[x])*chains(tuple(tail))
                +weights[x]*chains(good)*euler(weights[y] for y in tail if y not in good))
    return chains(TRIPLES)


def cone(m,chains):
    # Horizontal components, recorded by the weights of their cells.
    cells = sum(chains,[])
    end = [a/b for a in cells for b in cells]
    if m==1:
        # Row chart. B=g(A), and the monic polynomial is charpoly(A).
        return euler([q,q**2,q**3]+[u*x for x in end])
    starts,ends = [a[0] for a in chains],[a[-1] for a in chains]
    # In original ambient coordinates add beta I^* to the transposed
    # slice. Together with the extra high level u this gives u End(W)
    # less the nine bottom-to-top coefficients (see the note).
    extra = [u*x for x in end]
    for a,b in product(starts,ends):
        extra.remove(u*a/b)
    return euler([u,q,q**2]+extra)*plucker(tuple(starts),tuple(ends))


def endpoint_check(mu,nu,lam,chains,ambient,actual):
    # Compare in the original Hilbert ambient as well. Give the nested
    # normal coordinates C only their physical weights. Work with lists
    # of factors to keep the two-variable exterior products small.
    from check_flow_tangent_cone import centralizer
    k = sum(mu)
    s = sum(i>=2 for i in mu)
    V,H = [[sum(a>i for a in shape) for i in range(lam[0])] for shape in (nu,lam)]
    h = [a-b for a,b in zip(H,V)]
    active = [i for i,d in enumerate(h) if d]
    # B, A, C_{h,s} from f8eca6e §2, (3)-(4). Compute E=top/bot.
    top,bot,mixed = [],[],[]
    for shape,heights in ((nu,V),(lam,H)):
        for j,row in enumerate(shape):
            for i in range(row):
                arm,leg = row-i-1,heights[i]-j-1
                upper = (shape==nu)==bool(h[i])
                top.append(q**(arm+int(upper))*u**(-leg-int(not upper)))
                mixed.append(q**(-arm)*u**(H[i]-j) if shape==nu else q**(arm+1)*u**(1+j-V[i]))
    scalar = L((-1)**k)
    for i,j in combinations(active,2):
        scalar *= beta**(-h[j])
        for heights,num,div in [(H,top,bot),(V,bot,top)]:
            for p in range(1,heights[i]-heights[j]+1):
                x = q**(j-i)*u**(-p)
                num.append(x)
                div.append(beta*x)
    high = []
    for i,j in product(active,repeat=2):
        assert h[j]>=s
        for p in range(h[j]):
            x = q**(1+i-j)*u**(1+V[i]-H[j]+p)
            if p>=s:
                top.append(x)
            if p>=s and p<h[i]:
                high.append(x)
            bot.append(x/beta)
    # Module note 98eda0f Prop. 4 and Lemma 7. Compute C from
    # the actual simultaneous centralizer on the skew diagram.
    skew = {(i,j) for i in active for j in range(V[i],H[i])}
    E = centralizer(skew,((1,0),(0,1)))
    for i,j in E.elements():
        mixed.remove(beta*q**(-i)*u**(-j))
    # For horizontal strips H_y=End(W), E=End_x(W). The image
    # of commutation with x is H_y/E. The beta-duals are padding.
    extra = []
    if s==1:
        cells = sum(chains,[])
        extra = [beta*b/a for a,b in product(cells,repeat=2)]
        for x,y in product(chains,repeat=2):
            for p in range(min(len(x),len(y))):
                extra.remove(beta*y[-1-p]/x[0])
    physical = [a.subs(w=1,v=1) for a in extra]
    assert all(x!=1 for x in top+bot+mixed+high+physical)
    D = (-1)**sum(lam)*q**sum(comb(i,2) for i in mu+nu)*u**(-sum(comb(i+1,2) for i in H))
    shift = q**sum(comb(i,2) for i in mu)*u**(-comb(k+1,2))
    assert scalar*shift*euler(top+physical)==D*euler(bot+mixed+high)
    # Independently form the slice numerator without the extra coordinates.
    # Then restore the nested normals and the discarded high levels.
    if s==2:
        core = ambient
    elif mu==(3,):
        # Directly in the commuting slice, the variation of B lies
        # in u End_x(W), with the other B entries already eliminated.
        vertical = [u*x[0]/y[-1-p] for x,y in product(chains,repeat=2)
                    for p in range(min(len(x),len(y)))]
        core = euler([q,q**2,q**3]+vertical)
    else:
        # Transposed hook: restore its one high-level equation (weight u),
        # while passing back through the slice. See the derivation in the note.
        core = euler([q,q**2,u,u])*plucker(tuple(x[0] for x in chains),
                                          tuple(x[-1] for x in chains))
    assert core*euler(extra)==ambient
    full = core*euler(mixed+high)
    assert full and scalar*euler(top+physical)*actual==den*D*euler(bot+extra)*full
    frozen = scalar*euler(top)*actual==den*D*euler(bot)*full
    assert frozen==(euler(extra)==euler(physical))
    print('  full K terms',len(full.dict()),'untwisted endpoint works:',frozen,
          'padding:',extra,flush=True)
    assert frozen==(s==2 or len(chains)==k)


def check(mu,nu,lam):
    skew = [(i,j) for j,k in enumerate(lam) for i in range((nu+(0,)*len(lam))[j],k)]
    rows = sorted(set(j for i,j in skew))
    assert len(set(i for i,j in skew)) == len(skew)
    twists = ([w,v,1] if len(rows)==3 else [w,1])
    chains = [[L(q**i*u**j*a) for i,j in skew if j==r] for r,a in zip(rows,twists)]
    m = len(mu)
    k = sum(mu)
    assert len(skew)==k and mu==(3,)+(1,)*(m-1)
    actual = flows(m,sum(chains,[]))
    ambient = cone(m,chains)
    expected = q**3*u**(-k*(k+1)//2)*ambient
    diff = actual-den*expected
    print(mu,nu,lam,'K terms',len(expected.dict()),'difference terms',len(diff.dict()),
          'physical difference terms',len(diff.subs(w=1,v=1).dict()),flush=True)
    assert expected and not diff
    endpoint_check(mu,nu,lam,chains,ambient,actual)



def two_column(k,paths,gap):
    # First input (2,2,1^(k-4)), two vertical chains of lengths k-2 and 2.
    # nu=(gap,gap); lambda=(gap+1,gap+1,1^(k-2)).
    t = u**-1
    a = k-2
    starts = [u**2, q**gap*w]
    heights = [a,2]
    M = [[q*u**(1-heights[j])*x/y for j,y in enumerate(starts)] for x in starts]
    # fd31fdf (13) with the common scalar restored.
    U = lambda i:q*t**(i-1)-1
    common = (q-1)*prod(t**j-1 for j in range(1,k-3))
    c11 = U(2)*U(k-2)*U(k-1)
    c2 = -(t-1)*(q+1)*U(k-2)*U(k-1)
    c1 = -(q-1)*(t+1)*U(k-1)*(t**(k-2)-1)
    c0 = (q-t)*(t**(k-3)-1)*(t**k-1)
    @cache
    def factor(first,second,used,A,B):
        h = int(first)+int(second)
        d = 2*(1+z)*(eta*(1+z))**(2-h)
        f = c11*beta**2*d
        if not B:
            f += c2*beta*[den,eta*(2+z),2][h]
            if not second:
                f += c1*beta*2*(1+z)*eta*(1 if first else eta*(1+z))
            if not h:
                f += c0*den
        return f*eta**used*(-eta*z**(A-1) if A else 1)*(eta*u**B if B else 1)
    # Retain both source totals to allow unequal column heights.
    total = L.zero()
    for (r,c),hist in paths.items():
        total += sum(mult*factor(*key) for key,mult in hist.items())*prod(
            (q*x)**i*(u**(1-h)/x)**j for x,h,i,j in zip(starts,heights,r,c))
    actual = common*total
    # Graph in bdf12e8, §1. After exchanging M with its conjugate variable
    # the potential is cubic to lowest order. Normals are M, P*, V*, R_0.
    normals = [beta/(M[i][j]*u**l) for i,j,l in product(range(2),repeat=3)]
    normals += [beta/u**(2-l) for l in range(2)]
    normals += [beta*q/u**(a-l) for l in range(2)]
    normals += [u**i for i in range(1,a-1)]
    expected = q**2*t**(k*(k+1)//2)*euler(normals)
    diff = actual-den*expected
    print('two-column',k,gap,'terms',len(expected.dict()),'difference',len(diff.dict()),flush=True)
    assert expected and not diff
    endpoint_check((2,2)+(1,)*(k-4),(gap,gap),(gap+1,gap+1)+(1,)*a,
                   None,euler(normals),actual)


def grouped_square():
    from check_flow_tangent_cone import square_masks
    _,through_paths = square_flows()
    masks2 = square_masks()
    out = {}
    count = 0
    for r,c in set((r,c) for r,c,_ in masks2):
        hist = Counter()
        for (x,y,level),mult in masks2.items():
            rem = tuple(i-j for i,j in zip(r+c,x+y))
            if min(rem)<0:
                continue
            for key,val in through_paths[rem[:2],rem[2:]].items():
                count += val*mult
                hist[key] += (-1)**sum(x)*mult*val*u**level
        out[r,c] = hist
    assert count==194878
    return out


if __name__=='__main__':
    paths = grouped_square()
    two_column(4,paths,2)
    two_column(5,paths,1)
    check_straightening()
    check((3,),(2,1),(3,2,1))
    check((3,),(1,),(3,1))
    check((3,1),(2,1),(4,2,1))
