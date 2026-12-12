"""Truncated equations in border charts of the union correspondence.

Use the incidence, product and trace equations (a), (c), (d) of
hidden_structure_2/positivity_notes.md §§60, 67 (December 2026). Their
lowest forms need not generate the whole tangent-cone ideal.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import product

from gsg import add, echelon, quotient
from sage.all import QQ, matrix


def shift(v, w):
    return v[0] + w[0], v[1] + w[1]


def accumulate(a, b, factor=1):
    for m, c in b.items():
        add(a, m, factor * c)


def mul(a, b, order=2):
    """Multiply two polynomials through the given total degree."""
    result = {}
    for m, c in a.items():
        for n, d in b.items():
            if len(m) + len(n) <= order:
                add(result, tuple(sorted(m + n)), c * d)
    return result


X, Y = (1, 0), (0, 1)


class Chart:
    """A border variable for every coefficient of every border monomial."""

    def __init__(self, part, weights, order=2):
        self.order = order
        self.boxes = [(i, j) for j, width in enumerate(part) for i in range(width)]
        self.border = sorted(
            {shift(b, z) for b in self.boxes for z in (X, Y)} - set(self.boxes)
        )
        self.relations = {}
        self.start = len(weights)
        for m in self.border:
            f = {m: {(): 1}}
            for b in self.boxes:
                f[b] = {(len(weights),): -1}
                weights.append((m[0] - b[0], m[1] - b[1]))
            self.relations[m] = f
        self.reduce = lru_cache(None)(self._reduce)

    def _reduce(self, m):
        """Column for x^i y^j acting on 1 in the box basis, through the chart order."""
        if m in self.boxes:
            return {m: {(): 1}}
        if m in self.relations:
            return {b: {k: 1 for k in self.relations[m][b]} for b in self.boxes}
        v = X if m[0] else Y
        return self.step(self.reduce((m[0] - v[0], m[1] - v[1])), v)

    def step(self, vec, v):
        """Apply one multiplication matrix to a vector."""
        ans = {}
        for b, c in vec.items():
            for k, d in self.reduce(shift(b, v)).items():
                accumulate(ans.setdefault(k, {}), mul(c, d, self.order))
        return {k: r for k, r in ans.items() if r}

    def commuting(self):
        for b in self.boxes:
            a = self.step(self.reduce(shift(b, X)), Y)
            c = self.step(self.reduce(shift(b, Y)), X)
            for k, r in c.items():
                accumulate(a.setdefault(k, {}), r, -1)
            yield from a.values()

    def evaluate(self, f):
        ans = {}
        for m, c in f.items():
            for k, d in self.reduce(m).items():
                accumulate(ans.setdefault(k, {}), mul(c, d, self.order))
        yield from ans.values()

    def trace(self, m):
        value = {}
        for b in self.boxes:
            accumulate(value, self.reduce(shift(b, m)).get(b, {}))
        return value


def equations(a, b, c):
    """Use Iλ ⊂ Iμ ∩ Iν, Iμ Iν ⊂ Iλ and additivity of traces."""
    if not a.order == b.order == c.order:
        raise ValueError("All three charts must use the same jet order")
    for chart in (a, b, c):
        yield from chart.commuting()
    for f in c.relations.values():
        yield from a.evaluate(f)
        yield from b.evaluate(f)
    for f, g in product(a.relations.values(), b.relations.values()):
        h = {}
        for (i, r), (j, s) in product(f.items(), g.items()):
            accumulate(h.setdefault(shift(i, j), {}), mul(r, s, c.order))
        yield from c.evaluate(h)
    for d in range(1, len(c.boxes) + 1):
        for i in range(d + 1):
            m = (i, d - i)
            h = c.trace(m)
            accumulate(h, a.trace(m), -1)
            accumulate(h, b.trace(m), -1)
            yield h


def jets(triple):
    """Cancel all first-order terms before taking the quadratic initial forms."""
    weights = []
    charts = [Chart(shape, weights) for shape in triple]

    def ordered(f):
        if () in f:
            raise ValueError("Nonzero constant in the union equations")
        return {((-1,) + k if len(k) == 1 else k): QQ(v) for k, v in f.items()}

    basis = echelon(ordered(f) for f in equations(*charts))
    forms = []
    for p, f in basis.items():
        if p[0] == -1:
            forms.append({(j,): v for (i, j), v in f.items() if i == -1})
        else:
            forms.append(f)
    return charts, weights, forms


def symplectic(charts, n):
    """Pull back tr(dX ∧ dY) from the multiplication matrices, with signs +,+,−."""
    omega = matrix(QQ, n, n)
    for chart, sign in zip(charts, (1, 1, -1)):
        for b, c in product(chart.boxes, repeat=2):
            dx = chart.reduce(shift(b, X)).get(c, {})
            dy = chart.reduce(shift(c, Y)).get(b, {})
            for i, j in product(dx, dy):
                if i and j:
                    omega[i[0], j[0]] += sign
                    omega[j[0], i[0]] -= sign
    return omega


def close(forms, inv):
    """Compute the span generated under the constant Poisson bracket."""
    pairings = [r.dict() for r in inv.rows()]
    gradients = []
    basis = {}

    def insert(row):
        while row:
            p = min(row)
            if p not in basis:
                basis[p] = {k: v / row[p] for k, v in row.items()}
                grad = defaultdict(dict)
                for (i, j), c in basis[p].items():
                    add(grad[i], j, c)
                    add(grad[j], i, c)
                gradients.append(grad)
                return
            accumulate(row, basis[p], -row[p])

    for f in forms.values():
        insert(f.copy())
    for r, df in enumerate(gradients):
        field = defaultdict(dict)
        for i, row in df.items():
            for k, c in pairings[i].items():
                accumulate(field[k], row, c)
        for dg in gradients[:r]:
            g = {}
            for i in field.keys() & dg.keys():
                for j, c in field[i].items():
                    for k, d in dg[i].items():
                        add(g, (min(j, k), max(j, k)), c * d)
            insert(g)
    return echelon(basis.values())


def radical_derivatives(quadrics, radical):
    """Take brackets with the available linear initial forms.

    Their Hamiltonian vectors span the symplectic orthogonal of the linear
    space. Coisotropy identifies it with the radical of the restricted form.
    """
    directions = [row.dict() for row in radical.rows()]
    for f in quadrics:
        derivatives = defaultdict(dict)
        for (i, j), c in f.items():
            for a, b in ((i, j), (j, i)):
                for k, v in directions[a].items():
                    add(derivatives[k], (b,), c * v)
        yield from derivatives.values()


def model(triple):
    """Compute the quadratic model in the symplectic quotient.

    Bracket linear and quadratic initial forms until the linear part stops
    growing. Check that the common vertex equals the symplectic radical
    before computing brackets on the quotient.
    """
    charts, w, eq = jets(triple)
    linear = [f for f in eq if len(next(iter(f))) == 1]
    quadrics = [f for f in eq if len(next(iter(f))) == 2]
    original = len(linear)
    omega = symplectic(charts, len(w))
    while True:
        tangent, ids, section, forms = quotient(len(w), linear + quadrics)
        restriction = tangent.transpose() * omega * tangent
        nt = tangent.ncols()
        if restriction.rank() != 2 * (nt - 2 * sum(triple[2])):
            raise ValueError("Linear space failed the coisotropy check")
        radical = tangent * restriction.right_kernel().basis_matrix().transpose()
        larger = echelon(linear + list(radical_derivatives(quadrics, radical)))
        if len(larger) == len(linear):
            break
        linear = list(larger.values())
    reduced = section.transpose() * omega * section
    if restriction.rank() != len(ids) or reduced.rank() != len(ids):
        raise ValueError("Quadratic vertex differs from the symplectic radical")
    closed = close(forms, reduced.inverse()) if ids else {}
    return (
        dict(
            tangent_dim=int(nt),
            extra_linear=len(linear) - original,
            vertex_dim=int(nt - len(ids)),
            initial_quadrics=len(forms),
        ),
        [w[i] for i in ids],
        section,
        closed,
    )
