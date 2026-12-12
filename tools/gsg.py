"""Linear stabilizers and geometric Weyl groups of quadratic cone models over C.

Quadrics are sparse dictionaries indexed by sorted pairs of coordinate indices.
Matrices act by substitution x_i -> sum_j A[i,j] x_j. All coefficients of the
input, linear reductions and Lie algebra computations are rational.
"""

from collections import defaultdict

from sage.all import (
    QQ,
    QQbar,
    ZZ,
    Graph,
    PermutationGroup,
    identity_matrix,
    matrix,
    prod,
    vector,
)


def add(row, key, value):
    """Accumulate a sparse coefficient."""
    s = row.get(key, 0) + value
    if s:
        row[key] = s
    else:
        row.pop(key, None)


def echelon(rows):
    """Return the reduced row basis as a dictionary indexed by pivot."""
    basis = {}
    for source in rows:
        row = dict(source)
        while row:
            p = min(row)
            if p not in basis:
                basis[p] = {k: v / QQ(row[p]) for k, v in row.items()}
                break
            c = row[p]
            for k, v in basis[p].items():
                add(row, k, -c * v)
    for p in sorted(basis, reverse=True):
        for q in basis:
            if q < p and p in basis[q]:
                c = basis[q][p]
                for k, v in basis[p].items():
                    add(basis[q], k, -c * v)
    return {p: basis[p] for p in sorted(basis)}


def substitute(forms, change):
    """Substitute x = change * y in quadrics."""
    cols = [r.dict() for r in change.rows()]
    for f in forms:
        g = {}
        for (i, j), a in f.items():
            for k, u in cols[i].items():
                for ell, v in cols[j].items():
                    add(g, (min(k, ell), max(k, ell)), a * u * v)
        yield g


def quotient(n, forms):
    """Restrict to the tangent space and then to a complement of the vertex."""
    linear = echelon(f for f in forms if len(next(iter(f))) == 1)
    free = [i for i in range(n) if (i,) not in linear]
    change = matrix(QQ, n, len(free))
    for k, j in enumerate(free):
        change[j, k] = 1
        for (i,), row in linear.items():
            change[i, k] = -row.get((j,), 0)
    qs = [f for f in forms if len(next(iter(f))) == 2]
    forms = echelon(substitute(qs, change))
    # Coefficients of directional derivatives give the common radical.
    rows = []
    for f in forms.values():
        df = defaultdict(dict)
        for (i, j), a in f.items():
            add(df[i], j, a)
            add(df[j], i, a)
        rows.extend(df.values())
    pivots = list(echelon(rows))
    section = change.matrix_from_columns(pivots)
    return (
        change,
        [free[i] for i in pivots],
        section,
        echelon(substitute(qs, section)),
    )


def lie(n, forms, blocks=None):
    """Basis of the Lie stabilizer, optionally commuting with a given grading."""
    # Reduce each monomial modulo the quadratic row space. For each generator
    # f and each remainder term m, the coefficient of m in D_A f must vanish.
    rem = {p: {k: -v for k, v in row.items() if k != p} for p, row in forms.items()}
    choices = [
        [k for k in range(n) if blocks is None or blocks[i] == blocks[k]]
        for i in range(n)
    ]

    def constraints():
        for f in forms.values():
            eqs = defaultdict(dict)
            for (a, b), c in f.items():
                for i, j in ((a, b), (b, a)):
                    for k in choices[i]:
                        m = min(j, k), max(j, k)
                        if m in rem:
                            for t, d in rem[m].items():
                                add(eqs[t], (i, k), c * d)
                        else:
                            add(eqs[m], (i, k), c)
            yield from eqs.values()

    # Eliminate short constraints first to avoid dense intermediate rows.
    reduced = echelon(sorted(constraints(), key=len))
    result = []
    for i in range(n):
        for j in choices[i]:
            if (i, j) not in reduced:
                data = {p: -r[i, j] for p, r in reduced.items() if (i, j) in r}
                data[i, j] = 1
                result.append(matrix(QQ, n, n, data))
    return result


def split_basis(n, forms, weights):
    """Try to find rational eigenlines by refining the given torus weight spaces."""
    space = lie(n, forms, weights)
    change = identity_matrix(QQ, n)
    while len(set(weights)) < n:
        # A commuting semisimple element acts by scalars on the generalized
        # eigenspaces of the original element. Only split over QQ. The final
        # test of diagonal weights is independent of the search heuristic.
        best = len(set(weights))
        chosen = None
        for a in space:
            factors = list(a.charpoly().factor())
            if any(f.degree() != 1 for f, e in factors):
                continue
            blocks = defaultdict(list)
            for i, w in enumerate(weights):
                blocks[w].append(i)
            cols, labels = [], []
            for w, ids in blocks.items():
                b = a.matrix_from_rows_and_columns(ids, ids)
                for f, e in b.charpoly().factor():
                    nil = b + f[0] * identity_matrix(QQ, len(ids))
                    for u in (nil**e).right_kernel().basis():
                        cols.append(vector(QQ, n, dict(zip(ids, u))))
                        labels.append((w, f[0]))
            if len(set(labels)) > best:
                best = len(set(labels))
                chosen = matrix(QQ, cols).transpose(), labels
        if chosen is None:
            break
        m, weights = chosen
        change = change * m
        inv = m.inverse()
        space = [inv * a * m for a in space]
        off = [(i, j) for i in range(n) for j in range(n) if weights[i] != weights[j]]
        constraints = matrix(QQ, [[a[i, j] for i, j in off] for a in space])
        space = [
            sum(c * a for c, a in zip(row, space) if c)
            for row in constraints.left_kernel().basis()
        ]
    return change


def incidence_graph(n, forms):
    """Build the colored graph of intrinsic quadratic support blocks."""
    # Reduced rows have minimal support. Every row is a sum of these, so
    # their connected components are the finest direct sum on monomials.
    support = Graph()
    for p, row in forms.items():
        support.add_vertex(p)
        support.add_edges((p, m) for m in row if m != p)
    graph = Graph()
    graph.add_vertices(range(n))
    colors = defaultdict(list)
    colors["coordinates"] = list(range(n))
    k = n
    for block in support.connected_components(sort=False):
        root = k
        colors["block", len(block), sum(m in forms for m in block)].append(root)
        k += 1
        for i, j in block:
            colors["term", i == j].append(k)
            graph.add_edge(root, k)
            graph.add_edge(k, i)
            if i != j:
                graph.add_edge(k, j)
            k += 1
    return graph, [colors[k] for k in sorted(colors, key=str)]


def incidence(n, forms):
    """An upper bound from intrinsic components of the quadratic row space."""
    graph, colors = incidence_graph(n, forms)
    return graph.automorphism_group(partition=colors)


class Diagonal:
    """Diagonal stabilizer and equations for the scalar lifts of permutations."""

    def __init__(self, n, forms):
        self.forms = forms
        self.pairs = [(p, m) for p, f in forms.items() for m in f if p != m]
        # The ratio for a tail monomial m and pivot p has exponent m-p.
        M = matrix(
            ZZ,
            len(self.pairs),
            n,
            lambda i, j: self.pairs[i][1].count(j) - self.pairs[i][0].count(j),
        )
        D, U, V = M.smith_form()
        self.rank = M.rank()
        self.U, self.V = U, V
        self.powers = D.diagonal()[: self.rank]
        self.weights = V.matrix_from_columns(range(self.rank, n))
        self.torsion = [int(d) for d in D.diagonal() if d > 1]
        self.rels = [r.dict() for r in U.rows()[self.rank :]]
        self.n = n

    def lift(self, perm, construct=False, source=None):
        """Test or construct a scaled permutation from the source ideal to this one."""

        def push(m):
            i, j = m
            return tuple(sorted((perm[i], perm[j])))

        image = echelon(
            {push(m): a for m, a in row.items()}
            for row in (self.forms if source is None else source).values()
        )
        if image.keys() != self.forms.keys() or any(
            image[p].keys() != row.keys() for p, row in self.forms.items()
        ):
            return False
        b = [self.forms[p][m] / image[p][m] for p, m in self.pairs]

        def power(row):
            return prod((b[i] ** v for i, v in row.items()), QQ.one())

        if any(power(r) != 1 for r in self.rels):
            return False
        if not construct:
            return True
        # U M V = D. Write c = y^V. Each y_i^D_ii = b^U_i has a nonzero
        # complex solution. Set the unconstrained parameters equal to one.
        values = [power(self.U.row(i).dict()) for i in range(self.rank)]
        if construct == "radicals":
            return dict(
                powers=list(map(int, self.powers)),
                radicands=list(map(str, values)),
                exponents=[[int(self.V[i, k]) for k in range(self.rank)] for i in perm],
            )
        y = [
            value if d == 1 else QQbar(value).nth_root(d)
            for value, d in zip(values, self.powers)
        ]
        scalars = [
            prod(y[k] ** self.V[i, k] for k in range(self.rank)) for i in range(self.n)
        ]
        return [scalars[j] for j in perm]


def weyl(diagonal, cap=10000):
    """Compute the permutation image or stop if exact certification fails."""
    n = diagonal.n
    if len({tuple(w) for w in diagonal.weights.rows()}) != n:
        raise ValueError("The connected diagonal torus does not separate coordinates")
    gamma = incidence(n, diagonal.forms)

    def perm(g):
        return [int(g(i)) for i in range(n)]

    gens = [perm(g) for g in gamma.gens()]
    if not all(diagonal.lift(g) for g in gens):
        # Filtering the generators would miss liftable products.
        if gamma.order() > cap:
            raise ValueError(
                f"Graph order {gamma.order()} exceeds lift enumeration limit {cap}"
            )
        gens = [perm(g) for g in gamma if diagonal.lift(perm(g))]
    # Sage's one-line format uses 1-based labels.
    group = PermutationGroup(
        [[i + 1 for i in g] for g in gens], domain=list(range(1, n + 1))
    )
    return group, int(gamma.order())


def linear_data(n, forms, weights=None):
    """Find a rational weight basis if possible, then compute the full Lie algebra."""
    if n == 0:
        raise ValueError("Zero-dimensional quotient has trivial groups")
    change = identity_matrix(QQ, n)
    # Avoid building a large Smith transformation in the unsplit basis.
    pairs = [(p, m) for p, f in forms.items() for m in f if m != p]
    relations = matrix(
        QQ, len(pairs), n, lambda i, j: pairs[i][1].count(j) - pairs[i][0].count(j)
    )
    columns = relations.right_kernel().basis_matrix().columns()
    if len({tuple(w) for w in columns}) < n:
        change = split_basis(n, forms, weights or [0] * n)
        forms = echelon(substitute(forms.values(), change))
    diag = Diagonal(n, forms)
    return change, forms, lie(n, forms), diag


def analyze(n, forms, weights=None, cap=10000):
    """Compute the stabilizer of a cone in vertex-free coordinates.

    Return a change of coordinates, the reduced equations, a basis for the
    Lie algebra, diagonal subgroup and permutation group. The last two give
    the whole normalizer, via Diagonal.lift(g, construct=True). See §58.2
    of positivity_notes.md and the progress note for the generation argument.
    """
    change, forms, algebra, diag = linear_data(n, forms, weights)
    group, upper = weyl(diag, cap)
    return change, forms, algebra, diag, group, upper
