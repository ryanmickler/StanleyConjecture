import StanleyConj.HookRibbonInitialLine
import StanleyConj.HookRibbonTriangularTangent

/-!
# Coordinates of a triangular variation

Use the same rightward order on both lines of the circular complex,
reflecting positions and exchanging the colours on the second line.
In the commutator calculation a coordinate is addressed by two natural
numbers. In the circular complex it is addressed by a matrix and
two indices. We extend the line by zero to compare the two conventions.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Geo Finset

variable {p : ℕ} {K : Type*}

/-- The position of the given colour and index in the local rightward order. -/
def vertexPos (c : Bool) (i : Fin p) : ℕ := 2*i.val + c.toNat

/-- The triangular part of an array of physical matrix coordinates.
As in `lineEntry`, `pos = false` specifies the reflected line. -/
def lineVariation [Zero K] (pos : Bool) (v : NCoord p → K) (s t : ℕ) : K :=
  if h : s < t ∧ t < 2*p ∧ s % 2 ≠ t % 2 then
    v (lineEntry pos (decide (s % 2 = 1)) ⟨s/2,by omega⟩ ⟨t/2,by omega⟩)
  else 0

/-- The rightward inequality in matrix indices. -/
theorem vertexPos_lt_iff (c : Bool) (i j : Fin p) :
    vertexPos c i < vertexPos (!c) j ↔ i.val+c.toNat ≤ j.val := by
  cases c <;> simp [vertexPos]; omega

/-- The two vertex indices of an entry recover its value in
the allowed triangle and give zero in the opposite triangle. -/
theorem lineVariation_apply [Zero K] (pos c : Bool) (v : NCoord p → K) (i j : Fin p) :
    lineVariation pos v (vertexPos c i) (vertexPos (!c) j) =
      if i.val+c.toNat ≤ j.val then v (lineEntry pos c i j) else 0 := by
  unfold lineVariation
  split
  · next h =>
      rw [ite_eq_left ((vertexPos_lt_iff c i j).mp h.1)]
      congr 2
      · cases c <;> simp [vertexPos]
      · apply Fin.ext
        simp only [vertexPos]
        cases c <;> simp; omega
      · apply Fin.ext
        simp only [vertexPos]
        cases c <;> simp; omega
  · next h =>
      rw [ite_eq_right]
      intro he
      apply h
      exact ⟨(vertexPos_lt_iff c i j).mpr he,
        by cases c <;> simp [vertexPos]; omega,
        by cases c <;> simp [vertexPos]⟩

/-- Every indexed vertex lies on the local physical line. -/
theorem vertexPos_lt (c : Bool) (i : Fin p) : vertexPos c i < 2*p := by
  cases c <;> simp [vertexPos]; omega

/-- Each vertex has the indicated colour. -/
theorem vertexPos_mod (c : Bool) (i : Fin p) : vertexPos c i % 2 = c.toNat := by
  cases c <;> simp [vertexPos]

/-- Every vertex of the physical line has an index and a colour. -/
theorem exists_vertexPos {i : ℕ} (hi : i < 2*p) : ∃ c : Bool, ∃ x : Fin p, i = vertexPos c x := by
  refine ⟨decide (i%2 = 1),⟨i/2,by omega⟩,?_⟩
  simp only [vertexPos]
  by_cases h : i%2 = 1 <;> simp [h] <;> omega

end SymFun.HookRibbon.Circular.Tours
