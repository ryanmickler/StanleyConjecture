"""Recover candidate equations for the union correspondence from split point configurations.

The chart, sampling strategy and order filtration follow positivity_notes.md §§38, 40,
43.2 (7–8 December 2026) and positivity_window_torus.py in hidden_structure_2/code.
"""

from collections import defaultdict
from pathlib import Path
import sys

import numpy as np
from sage.all import GF, matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import quotient, substitute
from gsg_jets import jets, model, symplectic


def parameters(shape):
    """Haiman's two arrows per box, as (tail, head) in (x, y) exponents."""
    heights = [sum(width > j for width in shape) for j in range(shape[0])]
    for i, width in enumerate(shape):
        for j in range(width):
            yield (width, i), (j, heights[j] - 1)
            yield (j, heights[j]), (width - 1, i)


def chart(points, shape, arrows, p):
    """Interpolate each border monomial in the box basis for a batch of samples."""
    boxes = [(j, i) for i, width in enumerate(shape) for j in range(width)]
    columns = boxes + sorted({a for a, b in arrows})
    x, y = points.transpose(2, 0, 1)
    powers = []
    for z, m in [(x, max(a for a, b in columns)), (y, max(b for a, b in columns))]:
        v = [np.ones_like(z)]
        for _ in range(m):
            v.append(v[-1] * z % p)
        powers.append(v)
    a = np.stack([powers[0][i] * powers[1][j] % p for i, j in columns], axis=2)
    # We can discard a sample with a zero pivot even if another row order works.
    good = np.ones(len(points), dtype=bool)
    inv = np.array([0] + [pow(i, -1, p) for i in range(1, p)])
    for k in range(len(boxes)):
        pivot = a[:, k, k]
        good &= pivot != 0
        row = a[:, k, k + 1 :] * inv[pivot, None] % p
        a[:, :, k + 1 :] = (a[:, :, k + 1 :] - a[:, :, k, None] * row[:, None, :]) % p
        a[:, k, k + 1 :] = row
    return good, np.stack(
        [a[:, boxes.index(b), columns.index(t)] for t, b in arrows], axis=1
    )


def samples(triple, count, p, seed):
    """Evaluate the three charts on the two batches of points and their union."""
    rng = np.random.default_rng(seed)
    a, n = sum(triple[0]), sum(triple[2])
    blocks = []
    while count > 0:
        points = rng.integers(1, p, (count + 32, n, 2))
        valid = np.ones(len(points), dtype=bool)
        parts = []
        for pts, part in zip((points[:, :a], points[:, a:], points), triple):
            ok, values = chart(pts, part, list(parameters(part)), p)
            valid &= ok
            parts.append(values)
        block = np.concatenate(parts, axis=1)[valid][:count]
        blocks.append(block)
        count -= len(block)
    return np.concatenate(blocks)


def interpolate(triple, p, seed, limit=4900):
    """Interpolate by bidegree up to all weights of linear and quadratic terms."""
    w = [(i - k, j - h) for shape in triple for (i, j), (k, h) in parameters(shape)]
    grad = next(
        (
            (a, d - a)
            for d in range(2, 2 * sum(triple[2]) + 3)
            for a in range(1, d)
            if all(a * x + (d - a) * y > 0 for x, y in w)
        ),
        None,
    )
    if not grad:
        raise ValueError("No strictly positive grading in the chart")

    def degree(u):
        return grad[0] * u[0] + grad[1] * u[1]

    targets = set(w) | {(i + k, j + h) for i, j in w for k, h in w}
    # Compute proper divisor weights too. Leading monomials at smaller weights
    # remove multiples from the next interpolation matrices.
    levels = defaultdict(lambda: defaultdict(list))
    for i, wt in enumerate(w):
        levels[degree(wt)][wt].append((i,))
    maximum = max(map(degree, targets))
    F = GF(p)
    data = samples(triple, limit + 48, p, seed)
    initial = []
    leaders = set()
    for d in range(1, maximum + 1):
        for wt, bucket in sorted(levels.pop(d, {}).items()):
            if wt not in targets and not any(degree(t) > d for t in targets):
                continue
            mons = sorted(
                (
                    m
                    for m in bucket
                    if all(m[:i] + m[i + 1 :] not in leaders for i in range(len(m)))
                ),
                key=lambda m: (len(m), m),
            )
            k = len(mons)
            if k > limit:
                raise ValueError(f"{wt} needs {k} monomials (limit {limit})")
            if not k:
                continue
            ev = np.ones((k, k + 48), dtype=np.int64)
            for i, m in enumerate(mons):
                for j in m:
                    ev[i] = ev[i] * data[: k + 48, j] % p
            ker = (
                matrix(F, ev[:, : k + 16].tolist())
                .left_kernel()
                .basis_matrix()
                .echelon_form()
            )
            if ker.nrows() and ker * matrix(F, ev[:, k + 16 :].tolist()) != 0:
                raise ArithmeticError(f"Failed on test data at {wt}")
            for i, c in enumerate(ker.pivots()):
                leaders.add(mons[c])
                r = len(mons[c])
                if r <= 2:
                    initial.append(
                        {
                            m: int(ker[i, j])
                            for j, m in enumerate(mons)
                            if len(m) == r and ker[i, j]
                        }
                    )
            for m in mons:
                if m not in leaders:
                    for j in range(m[-1], len(w)):
                        wd = d + degree(w[j])
                        if wd <= maximum:
                            u = wt[0] + w[j][0], wt[1] + w[j][1]
                            levels[wd][u].append(m + (j,))
    return w, initial


def check(triple, p, seed):
    """Compare the linear and quadratic row spaces after the same chart restriction."""
    weights, initial = interpolate(triple, p, seed)
    charts, w, eq = jets(triple)
    tangent, ids, section, _ = quotient(len(w), eq)
    meta, _, _, closed = model(triple)
    # Select Haiman's parameters in the border chart.
    take = [
        chart.start + chart.border.index(t) * len(chart.boxes) + chart.boxes.index(b)
        for part, chart in zip(triple, charts)
        for t, b in parameters(part)
    ]
    assert [w[i] for i in take] == weights
    F = GF(p)
    H = tangent.matrix_from_rows(take).change_ring(F)
    assert H.rank() == meta["tangent_dim"]
    lin = [f for f in initial if len(next(iter(f))) == 1]
    L = matrix(F, [[f.get((i,), 0) for i in range(len(take))] for f in lin])
    assert L.rank() + H.rank() == len(take) and L * H == 0

    # Compare on the whole linear space, including the predicted vertex.
    J = [f for f in initial if len(next(iter(f))) == 2]
    omega = tangent.transpose() * symplectic(charts, len(w)) * tangent
    radical = tangent * omega.right_kernel().basis_matrix().transpose()
    projection = (
        section.augment(radical).solve_right(tangent)[: len(ids), :].change_ring(F)
    )
    n = H.ncols()

    def rows(forms):
        return matrix(
            F,
            [[f.get((i, j), 0) for i in range(n) for j in range(i, n)] for f in forms],
        )

    sampled = rows(substitute(J, H))
    assert sampled.rank() == len(closed)
    target = rows(
        substitute(
            ({m: F(c) for m, c in f.items()} for f in closed.values()), projection
        )
    )
    assert target.rank() == target.stack(sampled).rank() == len(closed)
    print(
        triple,
        p,
        seed,
        "linear rank",
        L.rank(),
        "quadratic rank",
        sampled.rank(),
        flush=True,
    )


if __name__ == "__main__":
    for t in [((2, 1), (2, 1), (3, 2, 1)), ((4, 2), (4, 2), (6, 4, 2))]:
        for prime, seed in [(32003, 20261212), (31991, 20261213)]:
            check(t, prime, seed)
