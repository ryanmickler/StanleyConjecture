"""Check the Lean window definitions against Sage's integral Jack basis.

Run from the repository with sage -python -B checks/mickler_windows.py,
after lake build StanleyConj.S6MicklerWindows. This is finite evidence,
not a Lean proof of the window conjecture.
"""

import json
import subprocess
from pathlib import Path

from sage.all import Partition, PolynomialRing, QQ, SymmetricFunctions, prod


EXPORT = """
import StanleyConj.S6MicklerWindows
import Lean.Data.Json.FromToJson.Basic

open Lean MacStanleySums.C2

def indices := List.finRange 3
def exterior (g : WindowGaps) (b : WindowBranch) (k : Fin 3) :=
  (windowShape g b k).rowLens.zipIdx.flatMap fun (width, row) =>
    (List.range width).filterMap fun col =>
      let c := (row, col)
      if c ∈ windowExterior g b k then some (c, decide (c ∈ windowUpper g b k)) else none

def branches : List Bool := [false, true]

#eval do
  let terms := petersenTerms.map fun (t : List ℕ × ℤ) =>
    (t.2, indices.map fun k => (markedStates t.1 k).map fun s => decide (s = HookState.U))
  let data := branches.flatMap fun (cols : Bool) =>
    (List.ofFn (fun i : Fin 128 => (List.range 7).map fun j => (i.val / 2^j) % 2)).filterMap
      fun gaps => do
        let [m1, m2, m3, n1, n2, r1, extra] := gaps | none
        let g : WindowGaps := ⟨m1, m2, m3, n1, n2, r1⟩
        let b := if cols then WindowBranch.cols extra else WindowBranch.rows extra
        let shapes := indices.map fun k => (windowShape g b k).rowLens
        if ((shapes.getD 2 []).sum > MAX_SIZE) then none else
          some (cols, gaps, shapes, indices.map (windowMarks g b), indices.map (exterior g b))
  IO.println (toJson (terms, data)).compress
"""


def hook(part, cell, upper, alpha):
    row, col = cell
    assert 0 <= row < len(part) and 0 <= col < part[row]
    arm = part[row] - col - 1
    leg = sum(width > col for width in part[row + 1 :])
    return leg + (arm + 1) * alpha if upper else leg + 1 + arm * alpha


def export_windows(max_size=9):
    """Read the 26 terms and all binary-gap windows up to the given output size."""
    root = Path(__file__).resolve().parents[1]
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=root, input=EXPORT.replace("MAX_SIZE", str(max_size)),
        text=True, stdout=subprocess.PIPE,
    )
    if result.returncode:
        raise RuntimeError(result.stdout)
    return json.loads(result.stdout)


def check():
    terms, windows = export_windows()
    field = PolynomialRing(QQ, "alpha").fraction_field()
    alpha = field.gen()
    integral_jack = SymmetricFunctions(field).jack(alpha).J()
    counts = [0, 0]
    assert sorted(c for c, _ in terms) == [-2] * 10 + [1] * 15 + [7]
    for cols, (gaps, (parts, (marks, exterior))) in windows:
        mu, nu, lam = map(Partition, parts)
        assert mu.size() + nu.size() == lam.size()
        assert all(len(set(map(tuple, cells))) == n for cells, n in zip(marks, [3, 3, 6]))
        e_mu, e_nu, e_lam = (
            prod(hook(p, c, upper, alpha) for c, upper in states)
            for p, states in zip(parts, exterior)
        )
        value = field.zero()
        for d, state in terms:
            p_mu, p_nu, p_lam = (
                prod(hook(p, c, s, alpha) for c, s in zip(cells, states, strict=True))
                for p, cells, states in zip(parts, marks, state, strict=True)
            )
            value += d * p_mu * p_nu / p_lam
        expected = (integral_jack(mu) * integral_jack(nu)).coefficient(lam)
        assert e_mu * e_nu / e_lam * value == expected, (cols, gaps, parts)
        counts[cols] += 1
    assert counts == [21, 30]
    print(f"Mickler windows: {counts[0]} row-branch and {counts[1]} column-branch identities pass.")


if __name__ == "__main__":
    check()
