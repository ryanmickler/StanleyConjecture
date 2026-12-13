"""Compute the connected Levi factor and lower central series for the survey.

See notes/geometric_symmetries/symmetry_groups.md for the central kernel argument.
"""

from collections import defaultdict
from itertools import combinations, product

from sage.all import Graph, QQ, ZZ, matrix, prod, vector

from gsg import add, echelon


def root_spaces(record, W, roots):
    """Group sparse matrices by torus character, distinguishing roots and radical."""
    zero = (0,) * W.ncols()
    spaces = defaultdict(list)
    for raw in record["lie_basis"]:
        a = {(i, j): QQ(c) for i, j, c in raw}
        chars = {tuple(W[i] - W[j]) for i, j in a}
        assert len(chars) == 1
        spaces[chars.pop()].append(a)
    assert len(spaces.pop(zero)) == W.ncols()
    assert all(len(spaces[e]) == 1 for e in roots)
    levi = {a: spaces.pop(a)[0] for a in roots}
    return levi, [row for space in spaces.values() for row in space]


def bracket(a, b):
    """Lie bracket of sparse matrices."""
    row = {}
    for (i, j), v in a.items():
        for (k, m), w in b.items():
            if j == k:
                add(row, (i, m), v * w)
            if i == m:
                add(row, (k, j), -v * w)
    return row


def series(U):
    """Dimensions of the nonzero terms of the lower central series."""
    dims = []
    basis = U
    while basis:
        if dims:
            assert len(basis) < dims[-1]
        dims.append(len(basis))
        basis = list(echelon(bracket(a, b) for a in U for b in basis).values())
    return dims


def center_data(simple, met):
    """Central cocharacters and the coroots of the simply connected cover."""
    e = matrix(ZZ, simple)
    h = matrix(ZZ, [(2 / (a * met * a)) * met * a for a in e.rows()]).transpose()
    z = e.right_kernel().basis_matrix().transpose()
    assert abs(h.augment(z).det()) > 0
    return h, z


def cartan_factors(simple, h):
    """Order the A chains by rank, then by a choice of endpoint."""
    A = matrix(ZZ, simple) * h
    graph = Graph([(i, j) for i, j in combinations(range(len(simple)), 2) if A[i, j]])
    graph.add_vertices(range(len(simple)))
    chains = []
    for part in graph.connected_components(sort=False):
        if any(graph.degree(i) > 2 for i in part):
            return None
        path = [min(i for i in part if graph.degree(i) < 2)]
        while len(path) < len(part):
            (k,) = set(graph.neighbors(path[-1])) - set(path)
            path.append(k)
        chains.append(path)
    return sorted(chains, key=lambda p: (len(p), p))


def central_codes(simple, h, z):
    """Return exponent tuples for the central kernel and its projection."""
    chains = cartan_factors(simple, h)
    if chains is None:
        return None
    moduli = [len(p) + 1 for p in chains]
    free = h.augment(z)

    def code(v):
        a = []
        for m, p in zip(moduli, chains):
            # On a chain of length m-1, a scalar of exponent s/m
            # has successive coroot coefficients i*s/m modulo Z.
            s = m * v[p[0]]
            assert s in ZZ and all(
                v[j] - (i + 1) * s / m in ZZ for i, j in enumerate(p)
            )
            a.append(int(s % m))
        return tuple(a)

    D, U, V = free.change_ring(ZZ).smith_form()
    central = set()
    derived = set()
    for t in product(*(range(q) for q in D.diagonal())):
        v = V * vector(QQ, [QQ(i) / q for i, q in zip(t, D.diagonal())])
        a = code(v)
        assert a not in central
        central.add(a)
        if all(i in ZZ for i in v[len(simple) :]):
            derived.add(a)
    return moduli, central, derived


def torus(n):
    """Format the central torus factors that split as a direct product."""
    assert n >= 0
    return "" if n == 0 else (" × T" if n == 1 else f" × T^{n}")


def identify(W, simple, metric, roots, orbits):
    """Give a connected Levi group using both central kernels, up to duals."""
    h, z = center_data(simple, metric)
    ranks = int(z.ncols())
    codes = central_codes(simple, h, z)
    if codes is None:
        # The 32 weights form a single minuscule orbit of D6.
        assert len(roots) == 60 and len(simple) == 6 and ranks == 1
        assert orbits == [32] and set((W * h).list()) <= {-1, 0, 1}
        return "T · HSpin(12)", None
    sizes, C, D = codes
    kernel = dict(sizes=sizes, projected=sorted(C), derived=sorted(D))
    if len(C) != prod(sizes):
        # The six factors split into three pairs on which D is constant.
        assert sizes == [2] * 6 and ranks == 4 and len(C) == 32 and len(D) == 4
        assert all(sum(a) % 2 == 0 for a in C)
        assert all(sum(a) in (0, 4) for a in D)
        assert len({tuple(a[j] for a in sorted(D)) for j in range(6)}) == 3
        return "hexagon Levi", kernel
    if len(D) == 1:
        assert ranks >= len(sizes)
        return " × ".join(f"GL({m})" for m in sizes) + torus(ranks - len(sizes)), kernel
    if sizes == [6]:
        assert len(D) == 3
        if W.nrows() == 20:
            assert orbits == [20] and set((W * h).list()) <= {-1, 0, 1}
        return "Λ³GL(6)" + torus(ranks - 1), kernel
    if sizes == [5]:
        assert len(D) == 5
        return "PGL(5)" + torus(ranks), kernel
    # In these cases the derived kernel is a single diagonal subgroup
    # of the centers, up to duality on individual factors.
    a = next(v for v in D if any(v))
    active = [m for m, b in zip(sizes, a) if b]
    other = [m for m, b in zip(sizes, a) if not b]
    assert active in ([4, 4], [2, 4], [2, 2, 2, 2], [3, 3], [5, 5])
    assert len(D) == min(active)
    assert all(b in (0, m // len(D), m - m // len(D)) for m, b in zip(sizes, a))
    assert ranks >= len(sizes) - 1
    factors = [f"GL({m})" for m in other] + ["P(" + ",".join(map(str, active)) + ")"]
    return " × ".join(factors) + torus(ranks - len(sizes) + 1), kernel


def group_name(levi, dimensions, components, coordinates, quadrics):
    """Use the representative's matrix group for each nonabelian radical."""
    group = levi
    if components != "1":
        group = f"({levi}) ⋊ {components}"
    if not dimensions:
        return group
    radical = (
        f"Ga^{dimensions[0]}"
        if len(dimensions) == 1
        else f"U[{coordinates}/{quadrics}]"
    )
    return f"{radical} ⋊ ({group})"
