"""Run sage -python -B checks/check_flow_margin_kernel.py from the root.

Three size-four skew diagrams, mu=(2,2). Test the Schur leading term,
normalized vertices and the Hom prediction for the slice Newton polygon.
Compute N by f8eca6e:notes/bdd_triple_kernel.md (6), with the coefficients
of fd31fdf:notes/bdd_kernel_flows.md (13). Recover the slice by division,
so this tests the predictions, not an independent cone identification.
"""
from itertools import combinations, permutations, product
from sage.all import binomial, prod
from check_flow_component_twists import L, q, u, w, v, beta, euler
from check_flow_tangent_cone import centralizer

cols = range(3)
pairs = list(combinations(cols, 2))


def divide(a, b):
    quotient, rem = a.quo_rem(b)
    assert not rem and quotient*b == a
    return quotient


def numerator(X, slots):
    t = u**-1
    a, b = q*t-1, q*t**2-1
    steps = [(a*a*b, (1, 1)), (-(t-1)*(q+1)*a*b, (2,)),
             (-(q-1)*(t+1)*b*(t**2-1), (1,)), ((q-t)*(t-1)*(t**4-1), ())]
    factors = {(i,j,d): X[j]*u**max(0,-d)-X[i]*u**max(0,d)
               for i,j in pairs for d in (-1,0,1)}
    total = L.zero()
    for coeff, sizes in steps:
        for path in product(*(combinations(cols, d) for d in sizes)):
            shifts = [0]*3
            unused = set(factors)
            term = coeff
            for subset in path:
                term *= beta**binomial(len(subset),2)
                for i,j in pairs:
                    if (i in subset) != (j in subset):
                        d = shifts[i]-shifts[j]
                        unused.remove((i,j,d))
                        term *= (X[j]*u**max(0,-d)*beta**int(j in subset)
                                 - X[i]*u**max(0,d)*beta**int(i in subset))
                for j in subset:
                    shifts[j] += 1
            term *= prod(factors[key] for key in unused)
            total += term*euler(m*beta**(-int(p<shifts[j])) for (i,j,p),m in slots.items())
    return divide((q-1)*total, prod(factors.values()))


def coefficient(poly, degree):
    return sum(c*q**(i-j)*binomial(j,degree)*w**a*v**b
               for (i,j,a,b),c in poly.dict().items())


def support(poly):
    return {(a,b) for i,j,a,b in poly.dict()}


def check(nu, lam, labels):
    V,H = [[sum(a>i for a in shape) for i in cols] for shape in (nu,lam)]
    h = [b-a for a,b in zip(V,H)]
    T = [w**a*v**b for a,b in labels]
    X = [q**(-i)*u**(-H[i])*T[i]**-1 for i in cols]
    slots = {(i,j,p):q**(1+i)*u**(1+V[i]+p)*T[i]*X[j]
             for i,j,p in product(cols,cols,range(2))}
    N = numerator(X,slots)
    # All three Littlewood-Richardson multiplicities are one.
    lead = euler([q,q**2,q**2,q**3])
    order = 0
    for (i,j,p),m in slots.items():
        D = i-j+H[j]-V[i]-p
        if D or T[i]!=T[j]:
            lead *= 1-q**D*T[i]*T[j]**-1
        else:
            order += 1
            lead *= j-i-int(p>=h[j])
    assert lead and all(not coefficient(N,d) for d in range(order))
    assert coefficient(N,order)==lead
    vertices = set()
    normalized = set()
    for perm in permutations(set(labels)):
        dom = prod(-m for (i,j,p),m in slots.items()
                   if perm.index(labels[i])>perm.index(labels[j]))
        vertex = next(iter(support(dom)))
        vertices.add(vertex)
        face = sum(c*q**i*u**j*w**a*v**b for (i,j,a,b),c in N.dict().items()
                   if (a,b)==vertex)
        assert face
        normalized.add(face*dom**-1)
    assert len(normalized)==1
    skew = {(i,j,*labels[i]) for i in cols for j in range(V[i],H[i])}
    x,y = (1,0,0,0),(0,1,0,0)
    E = centralizer(skew,(x,y))
    I = centralizer(skew,(y,))-E
    U = [beta*q**(-i)*u**(-j)*w**(-a)*v**(-b) for i,j,a,b in I.elements()]
    J = [m for (i,j,p),m in slots.items() if p>=min(h[i],h[j])]
    assert max(h)<=2
    K = divide(N, q**2*u**(-10)*euler(J+U))
    for P,segments in [(N,[next(iter(support(m))) for m in slots.values()]),
                       (K,[(-a,-b) for i,j,a,b in E.elements()])]:
        # Include all chamber directions and wall normals in type A2.
        for a,b in product(range(-2,3),repeat=2):
            assert max(a*i+b*j for i,j in support(P))==sum(
                max(0,a*i+b*j) for i,j in segments)
    print(nu,lam,'order',order,'vertices',sorted(vertices),'slice w range',
          min(i for i,j in support(K)),max(i for i,j in support(K)),
          'terms N,K',len(N.dict()),len(K.dict()),flush=True)


if __name__=='__main__':
    O,W,VV = (0,0),(1,0),(0,1)
    check((2,), (3,2,1), [O,O,W])
    check((2,1), (3,3,1), [W,O,O])
    check((2,1), (3,2,1,1), [O,VV,W])
