import StanleyConj.Hook21FlowInput
import StanleyConj.Hook21FlowStaircase
import StanleyConj.Hook21Schur
import StanleyConj.MacdonaldFlowLatticeFormula

/-!
# The Macdonald pairing from any triangulation of the hook cone

We combine the two first-column words with the bounded flow formula.
Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `def:gfrak`, `def:master`
and the lemma `thm:triexpansion` give the lattice factor and its open-face
expansion. The identities below compare them with the full numerator
𝒩₁(T). They include the separate column correction and allow arbitrary
column heights in the skew diagram. Only the divided form needs nonzero
ray denominators.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr Hook21
namespace MacdonaldFlow.Hook

variable {n k : ℕ} {ν lam : YoungDiagram} {P : YoungDiagram → SymFun QQt}

/-- The full hook polytope is the one-vertex capacity-one polytope.
The heterogeneous equality accounts for the dependent edge type. -/
theorem triplePolytope_hook (k : ℕ) (ν lam : YoungDiagram) :
    HEq (triplePolytope (hook21 k) ν lam) (polytope (growingColumns ν lam) 1 1) := by
  have h (r s : ℕ) (hr : r = 1) (hs : s = 1) :
      HEq (polytope (growingColumns ν lam) r s) (polytope (growingColumns ν lam) 1 1) := by
    subst r s
    rfl
  exact h _ _ (hook_parameters k).2.1 (hook_parameters k).2.2

/-- Positive skew size ensures at least one source and one sink. -/
theorem growing_pos (hs : (hook21 k).size + ν.size = lam.size) : 0 < growingColumns ν lam := by
  rw [hook21_size_eq] at hs
  apply card_pos.mpr
  apply Finset.Nonempty.image
  exact sdiff_nonempty.mpr fun h => by
    have hle : lam.size ≤ ν.size := card_le_card h
    omega

/-- For a vertical strip, n is one more than the Schur multiplicity.
In particular the lattice square has side C+1 in the multiplicity-C case. -/
theorem growing_eq_lr_add_one (hv : lam ∈ vStrips ν (k+2)) :
    (growingColumns ν lam : ℚ) = lrCoeff ν (hook21 k) lam + 1 := by
  rw [lrCoeff_hook21_of_vertical hv,sub_add_cancel]
  rfl

/-- Both Pieri terms as a function of the number h of occupied through
endpoints. The second term contributes precisely for zero throughput. -/
def hookCoefficient (k n h : ℕ) : QQt :=
  hookScalar k * ((macQ * macT^(k+1) - 1) * beta^(n-1) * sigma n eta h -
    (macT^(k+2) - 1) * (if h = 0 then 1 else 0))

/-- On every integral forward flow the only remaining sign is the parity
of the direct mask, after including the two terms of `hookCoefficient`. -/
theorem signedWeight_hook (hP : IsMacdonaldP macQ macT P) (k : ℕ) (hn : 0 < n)
    {f : Flow n 1 1} (hf : f ∈ flows n 1 1) :
    signedWeight P (hook21 k) f = (-1 : QQt)^(mask f).card *
      hookCoefficient k n (occupied (via f)) := by
  classical
  obtain ⟨Q,m,rfl⟩ := exists_assemble hf
  have hm := ((mem_flows_assemble Q m).mp hf).1
  have hne : (⊥ : YoungDiagram) ≠ rect 1 1 := fun he => by
    have h := oneBox_data.1
    rw [← he,MacCongruence.size_bot'] at h
    contradiction
  rw [signedWeight,words_one,sum_pair hne,(input_hook hP k).1,(input_hook hP k).2,
    empty_word Q hm,oneBox_word hn Q hm,via_assemble,mask_assemble,hookCoefficient]
  ring

/-- The signed numerator with arbitrary node values, before specialization
to the columns of a diagram. Each forward flow occurs once. -/
def weighted (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (R s : ℕ)
    (X Z : Fin n → QQt) : QQt :=
  ∑ f ∈ flows n R s, signedWeight P μ f * kernel X Z (margins f)

/-- Specializing the input to the hook gives a single bounded sum. -/
theorem weighted_hook (hP : IsMacdonaldP macQ macT P) (k : ℕ) (hn : 0 < n)
    (X Z : Fin n → QQt) :
    weighted P (hook21 k) 1 1 X Z = bounded (hookCoefficient k n) X Z := by
  apply sum_congr rfl
  intro f hf
  rw [signedWeight_hook hP k hn hf,mul_assoc]

/-- The full cleared numerator at physical nodes, with no restrictions
on the ray denominators. -/
theorem numerator_hook (hP : IsMacdonaldP macQ macT P) (k : ℕ)
    (hn : 0 < growingColumns ν lam) :
    clearedNumerator P (hook21 k) ν lam =
      bounded (hookCoefficient k (growingColumns ν lam)) (Xnode ν lam) (Znode ν lam) := by
  change weighted P (hook21 k) ((hook21 k).size - (hook21 k).length)
    ((hook21 k).colLen 1) (Xnode ν lam) (Znode ν lam) = _
  rw [(hook_parameters k).2.1,(hook_parameters k).2.2,weighted_hook hP k hn]

/-- The norm-cleared pairing is the endpoint factor times the sum over all
open faces, including the origin. This holds on the walls, even when the
endpoint factor vanishes. -/
theorem macPair_eq_faces (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam)
    (D : Triangulation (growingColumns ν lam)) :
    macPair macQ macT P (hook21 k) ν lam = endpointFactor ν lam 1 *
      ∑ G ∈ D.faces, clearedFace (hookCoefficient k (growingColumns ν lam))
        (node (Xnode ν lam) (Znode ν lam)) G := by
  have hm : 0 < (hook21 k).size := by rw [hook21_size_eq]; omega
  rw [macPair_eq_endpointFactor_mul_latticeSum hP hm hs hle,(hook_parameters k).2.2,
    numerator_hook hP k (growing_pos hs),D.bounded_eq_faces]

/-- After clearing the denominators, the one-box term is Mickler's lattice
factor times Δ. The column correction contributes a second multiple of Δ. -/
theorem bounded_hook_eq_latticeFactor (k : ℕ) {X Z : Fin n → QQt}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded (hookCoefficient k n) X Z = hookScalar k * delta (node X Z) *
      ((macQ * macT^(k+1) - 1) * beta^(n-1) * latticeFactor eta X Z - (macT^(k+2) - 1)) := by
  calc
    _ = hookScalar k * ((macQ * macT^(k+1) - 1) * beta^(n-1) * bounded (sigma n eta) X Z -
        (macT^(k+2) - 1) * bounded (fun h => if h = 0 then 1 else 0) X Z) := by
      simp only [bounded,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro f _
      unfold hookCoefficient
      ring
    _ = _ := by
      rw [(staircase n).bounded_sigma eta_ne hm,(staircase n).bounded_zero]
      ring

/-- Off the ray walls, the pairing factors through Mickler's rational
lattice factor 𝔤ₙ. The unexpanded term of degree zero in through flow
accounts for the subtracted column. -/
theorem macPair_eq_latticeFactor (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam)
    (hm : ∀ e, 1 - node (Xnode ν lam) (Znode ν lam) e ≠ 0) :
    macPair macQ macT P (hook21 k) ν lam = endpointFactor ν lam 1 *
      (hookScalar k * delta (node (Xnode ν lam) (Znode ν lam)) *
        ((macQ * macT^(k+1) - 1) * beta^(growingColumns ν lam-1) *
          latticeFactor eta (Xnode ν lam) (Znode ν lam) - (macT^(k+2) - 1))) := by
  rw [macPair_eq_faces hP hs hle (staircase _),← (staircase _).bounded_eq_faces,
    bounded_hook_eq_latticeFactor k hm]

end MacdonaldFlow.Hook
