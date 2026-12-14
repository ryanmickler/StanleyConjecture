#!/usr/bin/env python3
"""Small exact checks for the survey of flow polytopes and positivity.

Checks notes/inprogress/macdonald_flow_polytope/flow_polytopes_and_positivity.md,
§10, which lists the identities checked from §§3-7 of that note. These are
finite checks of the identities, independent of the general proofs. The
script computes neither a resolution of the tangent cone nor a positivity
certificate for the pairing.

Statements and ranges of inputs.

1. It counts the forests of the complete bipartite graph on n + n
   vertices by number of edges, for n = 2, 3, 4, and checks that there are
   n^(2n-2) spanning trees.
2. For (n, s) = (2, 1), (2, 2) and (3, 1), with one intermediate vertex, it
   compares the two descriptions of the viable direct masks at each pair
   of through margins, counts the faces of the cubes separately for every
   set of free slots, checks the Betti formula and the Euler sum of §5, and
   tests every two-sided transfer with both neighbours present together
   with the Hessian minors of §4. Each pair of through margins is counted
   once.
3. For T = ((2,1),(1);(2,1,1)) and the through block with one unit from
   the second source to the first sink, it evaluates the two rational
   specializations q = 1 + 2x, t = 1 + x of §6 at x = 1/100 and x = 1, and
   checks the sign of the cleared contribution.
4. For §7 it compares every power of z separately for active and inactive
   vertices with the marked Euler sum, in the one-vertex cases above and in
   both graphs of §4 with two intermediate vertices (n = 2, R = s = 2, with
   one or two internal arrows), distinguishing the first vertex. It
   computes the off-diagonal Hessian blocks and their determinants for
   these two graphs.
5. For §3 it counts the lattice points of the dilates 0 through 8 of the
   seven-dimensional polytope with (n, R, s) = (2, 1, 1), and computes its
   h*-vector and normalized volume.

Coordinates are ordered by all sink margins, then all source margins.

Command, from the repository root:

    python3 -B checks/check_flow_positivity.py

The script takes no options, uses only the Python 3 standard library, and
stops unless assertions are enabled. On 14 December 2026 it took under two
seconds.

Expected output:

    forests 2 [1, 4, 6, 4] total 15
    forests 3 [1, 9, 36, 84, 117, 81] total 328
    forests 4 [1, 16, 120, 560, 1784, 3936, 5632, 4096] total 16145
    n=2 s=1: 15 margins, 19 through pairs, 88 mask choices, 267 cube faces
      6 two-sided transfers, Hessian minor 16
      Hessian [[10, 10, 7, 4], [10, 0, 4, 0], [7, 4, 2, 2], [4, 0, 2, 0]]
      chessboards: 15 groups, 88 points, 15 different capacity and flux pairs
    through block x = 1/100 mask sum 6567293547049/6250000000000 cleared contribution 132994261621289299/1593906250000000000000000
    through block x = 1 mask sum -332 cleared contribution -1826
    n=2 s=2: 65 margins, 85 through pairs, 4624 mask choices, 55845 cube faces
      146 two-sided transfers, Hessian minor 1024
      chessboards: 616 groups, 4624 points, 81 different capacity and flux pairs
    n=2 R=s=2 arrows=1: 93040 points, off-diagonal block (334, 60, 60, 13), determinant 742
      chessboards: 21629 groups, 93040 points, 355 different capacity and flux pairs
    n=2 R=s=2 arrows=2: 194878 points, off-diagonal block (584, 97, 97, 19), determinant 1687
      chessboards: 49201 groups, 194878 points, 355 different capacity and flux pairs
    n=3 s=1: 328 margins, 571 through pairs, 26732 mask choices, 326619 cube faces
      864 two-sided transfers, Hessian minor 16
      chessboards: 328 groups, 26732 points, 328 different capacity and flux pairs
    2,1,1 dilates 0..8 [1, 88, 1443, 10736, 51165, 183504, 540519, 1378112, 3146553] h* [1, 80, 767, 1600, 823, 88, 1, 0] normalized volume 3360
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def margins(values, n):
    return tuple(sum(values[i*n:(i+1)*n]) for i in range(n)) + tuple(
        sum(values[j::n]) for j in range(n))


def combine(a, b, sign=1):
    return tuple(x+sign*y for x, y in zip(a, b))


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & mask


def forests(n):
    """Forest enumerator of the simple complete bipartite graph."""
    count = Counter()
    edges = list(product(range(n), range(n, 2*n)))
    for size in range(2*n):
        for forest in combinations(edges, size):
            lab = list(range(2*n))
            for a, b in forest:
                if lab[a] == lab[b]:
                    break
                lab = [lab[a] if x == lab[b] else x for x in lab]
            else:
                count[size] += 1
    return [count[i] for i in range(2*n)]


def cube_counts(vertices, m):
    """Build every face by joining the two parallel faces in one direction."""
    faces = {0: set(vertices)}
    for i in range(m):
        bit = 1 << i
        for free, old in list(faces.items()):
            new = {b for b in old if not b & bit and (b | bit) in old}
            if new:
                faces[free | bit] = new
    return {j: len(v) for j, v in faces.items()}


def test_masks(n, s):
    m = n*n*s
    full = (1 << m)-1
    masks = [margins([((p >> (i*s)) & ((1 << s)-1)).bit_count()
                      for i in range(n*n)], n) for p in range(full+1)]
    admissible = set(masks)
    assert len(admissible) == sum(x*s**i for i, x in enumerate(forests(n)))

    # Enumerate the projected forward masks, counting each exactly once.
    by_through = defaultdict(set)
    counts = Counter()
    for total in admissible:
        for p, mask in enumerate(masks):
            thru = combine(total, mask, -1)
            if min(thru) >= 0:
                by_through[thru].add(p)
                counts[total] += 1  # one-vertex routing
    assert counts.keys() == admissible

    # Independently route signed demands with unit capacities on the slots.
    vertices, supports = defaultdict(set), defaultdict(set)
    for f in product((-1, 0, 1), repeat=m):
        demand = margins([sum(f[i*s:(i+1)*s]) for i in range(n*n)], n)
        if min(demand) < 0:
            continue
        used = sum(1 << i for i, a in enumerate(f) if a)
        reverse = sum(1 << i for i, a in enumerate(f) if a < 0)
        for optional in subsets(full ^ used):
            vertices[demand].add(reverse | optional)
            supports[demand].add(used | optional)
    assert vertices == by_through
    faces = 0
    for d, masks_d in vertices.items():
        cubes = cube_counts(masks_d, m)
        # Verify the Betti formula separately for every set of free slots.
        rhs = Counter(j for h in supports[d] for j in subsets(full ^ h))
        assert cubes == rhs
        assert sum((-1)**j.bit_count()*k for j, k in cubes.items()) == 1
        faces += sum(cubes.values())
    print(f"n={n} s={s}: {len(admissible)} margins, {len(vertices)} through pairs, "
          f"{sum(counts.values())} mask choices, {faces} cube faces")
    return counts, vertices


def transfer_test(counts, n, s):
    """One vertex. Test every root exchange with two nonzero neighbours."""
    shifted = {a[:n]+tuple(n*s-i for i in a[n:]): b for a, b in counts.items()}
    hits = 0
    for a, b in shifted.items():
        for i, j in combinations(range(2*n), 2):
            move = tuple(int(k == i)-int(k == j) for k in range(2*n))
            p = shifted.get(combine(a, move), 0)
            q = shifted.get(combine(a, move, -1), 0)
            assert b*b >= p*q
            hits += int(p*q > 0)
    # A four by four principal matrix in a derivative of the normalization.
    a = [0]*n + [n*s]*n
    a[1] = s
    a[n] -= s+1
    a[n+1] -= 1
    slots = (0, 1, n, n+1)
    mat = [[shifted.get(tuple(z+(k == i)+(k == j) for k, z in enumerate(a)), 0)
            for j in slots] for i in slots]
    assert all(mat[i][j] == 0 for i, j in product((1, 3), repeat=2))
    scale = 2**s
    assert [[mat[i][j] for j in (1, 3)] for i in (0, 2)] == [
        [scale*((s+1)**2+s), scale*(s+1)], [scale*(s+1), scale]]
    print(f"  {hits} two-sided transfers, Hessian minor {(s*scale**2)**2}")
    if (n, s) == (2, 1):
        print("  Hessian", mat)


def check_chessboards(n, s, totals, arrows=0):
    """Group by one vertex, retaining all other direct levels as frozen."""
    # Bases are labelled by (activity, power of z). The other vertex, internal
    # routes and upper-level slots have constant weights on each group.
    from functools import lru_cache

    zero = (0,)*(2*n)
    boards = Counter(margins(board, n) for board in product((0, 1), repeat=n*n))

    @lru_cache(None)
    def euler(cap):
        return sum(mult*(-1)**sum(p[:n]) for p, mult in boards.items()
                   if all(i <= j for i, j in zip(p, cap)))

    @lru_cache(None)
    def check(cap, out):
        direct, expanded = Counter(), Counter()
        exact = 0
        for p, mult in boards.items():
            rem = combine(cap, p, -1)
            if min(rem) < 0:
                continue
            exact += mult
            h = sum(x > 0 for x in rem)
            active = (sum(rem[:n])+out > 0)
            for j in range(h+1):
                direct[active, j] += (-1)**(sum(p[:n])+j)*comb(h, j)*mult
        for mark in product((0, 1), repeat=2*n):
            j = sum(mark)
            expanded[True, j] += (-1)**j*euler(combine(cap, mark, -1))
        if out == 0:
            empty = (-1)**sum(cap[:n])*boards[cap]
            expanded[True, 0] -= empty
            expanded[False, 0] += empty
        assert not (direct-expanded or expanded-direct)
        return exact

    # For two vertices choose the first as distinguished. The second gets
    # all the internal flow. Its fixed boundary edges must balance it.
    assert s in (1, 2) and (arrows == 0 or s == 2)
    points = groups = 0
    for total in totals:
        for upper, mult in (boards.items() if s == 2 else [(zero, 1)]):
            rest = combine(total, upper, -1)
            if min(rest) < 0:
                continue
            frozen = product(*(range(x+1) for x in rest)) if arrows else (zero,)
            for other in frozen:
                out = sum(other[:n])-sum(other[n:])
                if out < 0:
                    continue
                ways = mult*(out+1 if arrows == 2 else 1)
                groups += ways
                points += ways*check(combine(rest, other, -1), out)
    assert points == sum(totals.values())
    print(f"  chessboards: {groups} groups, {points} points,"
          f" {check.cache_info().currsize} different capacity and flux pairs")


def two_vertices(vertices, parallel):
    """Two internal vertices with one or two forward arrows between them."""
    def ways(thru):
        r, c = thru[:2], thru[2:]
        # Choose how much of each boundary edge uses the first vertex.
        return sum(comb(i+j-k-l+parallel-1, parallel-1)
                   for i, j, k, l in product(*(range(a+1) for a in c+r))
                   if i+j >= k+l)

    counts = Counter()
    for thru, viable in vertices.items():
        routes = ways(thru)
        for p in viable:
            mask = margins([((p >> (i*2)) & 3).bit_count() for i in range(4)], 2)
            counts[combine(thru, mask)] += routes
    # Rows indexed by r1,x1 and columns by r2,x2 (xj = 4-cj).
    a, b, c, d = (counts[t] for t in (
        (1, 3, 3, 1), (1, 2, 3, 0), (0, 3, 2, 1), (0, 2, 2, 0)))
    assert not (counts[0, 4, 3, 1] or counts[0, 3, 3, 0])
    assert a*d != b*c
    print(f"n=2 R=s=2 arrows={parallel}: {sum(counts.values())} points,"
          f" off-diagonal block {a,b,c,d}, determinant {a*d-b*c}")
    check_chessboards(2, 2, counts, parallel)


def ehrhart():
    """Dilation of the 7-dimensional polytope with one level and one vertex."""
    vals = []
    for t in range(9):
        # In the dilate by t each slot takes one integer value from 0 through t.
        g = Counter(margins(tup, 2) for tup in product(range(t+1), repeat=4))
        vals.append(sum(mult for (u, v, w, x), mult in g.items()
                        for a, b, c, d in g if u <= a and v <= b and w <= c and x <= d))
    h = [sum((-1)**j*comb(8, j)*vals[i-j] for j in range(i+1)) for i in range(9)]
    assert vals[1] == 88 and h[8] == 0
    print("2,1,1 dilates 0..8", vals, "h*", h[:8], "normalized volume", sum(h))


def signed_test(vertices):
    # T=((2,1),(1);(2,1,1)). One unit from the second source to the first sink.
    P = vertices[1, 0, 0, 1]
    assert P == {p for p in range(16) if not p & 2} | {6}
    for x in (Fraction(1, 100), Fraction(1)):
        q, t = 1+2*x, 1+x
        w = (q*t, 1/t, q*q*t*t, q)
        v = sum(prod(-m for i, m in enumerate(w) if p & (1 << i)) for p in P)
        assert v == (1-q*t)*(1-q)*(1-q*q*t*t)+q*q*t
        # Positive remaining factors of this through block along this ray.
        block = (q-1)*(t-1)*(q*t*t-1)*(q/t)*(1-t/q)*w[1]*v
        assert (block > 0) == (x < 1)
        print("through block x =", x, "mask sum", v, "cleared contribution", block)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for n in (2, 3, 4):
        f = forests(n)
        assert f[-1] == n**(2*n-2)
        print("forests", n, f, "total", sum(f))
    for n, s in ((2, 1), (2, 2), (3, 1)):
        counts, vertices = test_masks(n, s)
        transfer_test(counts, n, s)
        check_chessboards(n, s, counts)
        if (n, s) == (2, 1):
            signed_test(vertices)
        if (n, s) == (2, 2):
            for parallel in (1, 2):
                two_vertices(vertices, parallel)
    ehrhart()
