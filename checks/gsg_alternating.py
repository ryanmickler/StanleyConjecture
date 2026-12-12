"""An alternating-matrix model for three triples with LR coefficient 3.

Run sage -python -B checks/gsg_alternating.py. This verifies an isomorphism
of quadratic ideals. See notes/progress/geometric_group_search.md for the
interpretation of the group generators and the tangent-cone question.
"""

from pathlib import Path
import sys
from itertools import combinations
from sage.all import Graph, QQ, matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import analyze, substitute, echelon, Diagonal
from gsg_jets import model


def alternating():
    """The 4 by 4 Pfaffians of A and the entries of AB, for alternating A and B."""
    pairs = list(combinations(range(7), 2))
    index = {p: i for i, p in enumerate(pairs)}
    rows = []
    for i, j, k, h in combinations(range(7), 4):
        rows.append(
            {
                (index[i, j], index[k, h]): 1,
                (index[i, k], index[j, h]): -1,
                (index[i, h], index[j, k]): 1,
            }
        )
    for i in range(7):
        for j in range(7):
            f = {}
            for k in range(7):
                if k != i and k != j:
                    a = index[tuple(sorted((i, k)))]
                    b = 21 + index[tuple(sorted((k, j)))]
                    f[a, b] = (1 if i < k else -1) * (1 if k < j else -1)
            rows.append(f)
    return echelon(rows)


def identify(F, G):
    """Recover the seven stars from the graph of unused pairs on the A orbit."""
    assert G.order() == 5040 and sorted(map(len, G.orbits())) == [21, 21]
    used = {m for row in F.values() for m in row}

    def occurs(i, j):
        return tuple(sorted((i, j))) in used

    A, B = ([int(i) - 1 for i in orbit] for orbit in G.orbits())
    if not any(occurs(i, j) for i, j in combinations(A, 2)):
        A, B = B, A
    free = Graph()
    free.add_vertices(A)
    free.add_edges((i, j) for i, j in combinations(A, 2) if not occurs(i, j))
    stars = sorted(tuple(sorted(c)) for c in free.cliques_maximal() if len(c) == 6)
    assert len(stars) == 7
    pairs = list(combinations(range(7), 2))
    a = [next(iter(set(stars[i]) & set(stars[j]))) for i, j in pairs]
    b = []
    for p in pairs:
        matches = [
            j
            for j in B
            if all(occurs(i, j) == bool(set(p) & set(q)) for i, q in zip(a, pairs))
        ]
        assert len(matches) == 1
        b.extend(matches)
    perm = a + b
    assert sorted(perm) == list(range(42))
    for g in G.gens():
        sigma = [
            stars.index(tuple(sorted(int(g(i + 1)) - 1 for i in star)))
            for star in stars
        ]
        for orbit in (a, b):
            for u, (i, j) in zip(orbit, pairs):
                k = pairs.index(tuple(sorted((sigma[i], sigma[j]))))
                assert int(g(u + 1)) - 1 == orbit[k]
    # A simultaneous permutation of the seven indices now determines g.
    # Since |G| = 7!, every such permutation occurs.
    D = Diagonal(42, F)
    T = alternating()
    s = D.lift(perm, construct=True, source=T)
    assert s
    M = matrix(QQ, 42, 42, {(i, j): s[i] for i, j in enumerate(perm)})
    assert M.is_invertible() and echelon(substitute(T.values(), M)) == F
    return M


def shear_check(Q):
    """Contract each basis four-form with A to obtain the additive shear of B."""
    pairs = list(combinations(range(7), 2))
    for indices in combinations(range(7), 4):
        M = matrix.identity(QQ, 42)
        for p in combinations(indices, 2):
            q = tuple(i for i in indices if i not in p)
            inversions = sum(i > j for i in p for j in q)
            M[21 + pairs.index(p), pairs.index(q)] = (-1) ** inversions
        assert echelon(substitute(Q.values(), M)) == Q


def alternating_section(nu):
    """A rational section from the two alternating matrices to the border chart."""
    triple = ((3, 2, 2), nu, (5, 4, 3, 2, 1))
    meta, w, S, Q = model(triple)
    assert (meta["tangent_dim"], meta["vertex_dim"], len(w), len(Q)) == (51, 9, 42, 84)
    B, F, L, D, G, upper = analyze(len(w), Q, w)
    assert len(L) == 85 and D.weights.ncols() == 8 and not D.torsion
    assert upper == G.order() == 5040
    # M substitutes the split coordinates into the alternating equations.
    # Thus z=M y, and the original border coordinates equal S B y.
    M = identify(F, G)
    assert echelon(substitute(Q.values(), B * M.inverse())) == alternating()
    return S * B * M.inverse()


if __name__ == "__main__":
    shear_check(alternating())
    for nu in [(4, 2, 2), (3, 3, 2), (3, 3, 1, 1)]:
        section = alternating_section(nu)
        assert section.rank() == 42
        print(
            nu,
            "alternating model verified, stabilizer dimension 85, Weyl group S7",
            flush=True,
        )
