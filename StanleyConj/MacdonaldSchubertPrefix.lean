import StanleyConj.MacdonaldSchubertBlocks
import StanleyConj.MacdonaldSchubertDet

/-!
# The prefix test on either input

Vanishing implication of `marker_moments.md`, Theorem 1 (17 December
2026, correction 19 December), for our ordered definition. The proof
uses the product of the two interval difference operators, without
the comparison with fillings. No assertion about signs is needed.
-/

noncomputable section
open Finset MvPolynomial KnopInterp MacCongruence
namespace SymFun.ColumnSplit
open Schubert

variable {n : ℕ} {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The simultaneous shift on the entire alphabet is a scalar on
homogeneous polynomials. -/
theorem full_shift {f : Alphabet n} {d : ℕ} (hf : f.IsHomogeneous d) :
    shiftOp macQ univ f = macQ^d • f := by
  have he : shiftOp macQ (univ : Finset (Fin n)) = ShiftedInterp.affineSubst n macQ 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftOp_X, ShiftedInterp.affineSubst]
  rw [he]
  ext a
  obtain ⟨β,rfl⟩ : ∃ β : Fin n → ℕ, mono β = a := Finsupp.equivFunOnFinite.symm.surjective a
  rw [coeff_affineSubst, coeff_smul, smul_eq_mul]
  by_cases h : size β = d
  · rw [h]
  have hn : (mono β).degree ≠ d := by
    exact fun he => h ((size_mono_sum β).symm.trans he)
  rw [hf.coeff_eq_zero hn, mul_zero, mul_zero]

/-- A prefix shift can move to the other input, with complementary
length. There is no claim that arbitrary renamings preserve orbit zeros. -/
theorem orbitZero_complement {α : Fin n → ℕ} {f g : Alphabet n} {d k : ℕ}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric) (hd : f.IsHomogeneous d) (hk : k ≤ n) :
    OrbitZero α (shiftOp macQ (slots n k) f * g) ↔
      OrbitZero α (shiftOp macQ (slots n (n-k)) g * f) := by
  have he := orbitZero_common (α := α) hf hg (Nat.sub_le n k) le_rfl
  rw [Nat.sub_sub_self hk, slots_self, full_shift hd, smul_mul_assoc,
    orbitZero_smul_iff (pow_ne_zero _ _root_.macQ_ne_zero), mul_comm f] at he
  exact he.symm

/-- Vanishing of the full-output orbit coordinates on each prefix
shift of the first input forces every individual contribution to be zero. -/
theorem schubertCoefficient_zero_of_prefix (hp : IsMacdonaldP macQ macT P)
    (hz : ∀ k ≤ lam.length, OrbitZero (ydFun lam.length lam)
      (shiftOp macQ (slots lam.length k) (toPoly lam.length (macJ macQ macT P μ)) *
        toPoly lam.length (macJ macQ macT P ν))) (S : Finset (Fin lam.length)) :
    schubertCoefficient hp μ ν lam S = 0 := by
  have hj : Sᶜ.card ≤ lam.length := by simpa using card_le_univ Sᶜ
  have h := blocks_zero (toPoly_isSymmetric _ _) (toPoly_isSymmetric _ _) hz hj
  rw [← position_det hp μ ν, zeroAt_map] at h
  rw [schubertCoefficient]
  apply mul_eq_zero_of_right
  apply orderedFunctional_zero_of_det hp
  rw [← positionWord_mul_sym (detLetters_sym _)]
  exact orbitZero_iff.mp (h.word Sᶜ lam.length) _ ⟨Equiv.refl _,rfl⟩

/-- In particular, for a hook in the second position one can test just
the shifted hook times the unchanged first input, without lowering. -/
theorem schubertCoefficient_zero_of_prefix_right (hp : IsMacdonaldP macQ macT P)
    (hz : ∀ k ≤ lam.length, OrbitZero (ydFun lam.length lam)
      (shiftOp macQ (slots lam.length k) (toPoly lam.length (macJ macQ macT P ν)) *
        toPoly lam.length (macJ macQ macT P μ))) (S : Finset (Fin lam.length)) :
    schubertCoefficient hp μ ν lam S = 0 := by
  apply schubertCoefficient_zero_of_prefix hp _ S
  intro k hk
  rw [orbitZero_complement (toPoly_isSymmetric _ _) (toPoly_isSymmetric _ _)
    (isHomogeneous_toPoly _ (isHomogeneous_macJ hp μ)) hk]
  exact hz _ (Nat.sub_le _ _)

end SymFun.ColumnSplit
