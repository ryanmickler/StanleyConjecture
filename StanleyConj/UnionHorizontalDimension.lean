import StanleyConj.UnionPunctualDimension
import StanleyConj.UnionCycleStratumCharts

/-!
# Dimension drop at shared support in the horizontal comparison

Source: `notes/skew_flag_lr/flag_pushforward.md`, §3 (29 December 2026).
Modify the parameter chart of `UnionCycleStratumCharts` by forgetting
the second punctual factor and retaining the vertical support coordinate
only at positions carrying no added multiplicity. The resulting parameter
ring has dimension strictly below the degree of the pushforward whenever
the old and added cycles meet. No bound on flag fibre dimensions is needed.
-/

noncomputable section
namespace UnionCorr.Horizontal
open Isospectral Finset
open scoped TensorProduct Classical

variable {n : ℕ}

/-- One horizontal coordinate at every position and a vertical coordinate
only off the added support. The bᵢ are the added multiplicities. -/
abbrev Positions (b : Fin n → ℕ) := Fin n ⊕ {i : Fin n // b i = 0}

/-- Parameter ring before imposing distinctness or the ideal inclusions.
The two punctual factors belong to the old and output schemes. -/
abbrev Chart (μ ρ : Fin n → YoungDiagram) (b : Fin n → ℕ) :=
  MvPolynomial (Positions b) ℂ ⊗[ℂ] (punctualProductChart μ ⊗[ℂ] punctualProductChart ρ)

/-- The parameter deficit is the number of shared support positions
when every position occurs in the output. -/
theorem parameter_count (a b : Fin n → ℕ) (hp : ∀ i, 0 < a i + b i) :
    Fintype.card (Positions b) + ((∑ i, (a i - 1)) + ∑ i, (a i + b i - 1)) +
      #{i | 0 < a i ∧ 0 < b i} = 2 * (∑ i, a i) + ∑ i, b i := by
  have he (i : Fin n) : 1 + (if b i = 0 then 1 else 0) +
      ((a i - 1) + (a i + b i - 1)) + (if 0 < a i ∧ 0 < b i then 1 else 0) =
        2*a i + b i := by
    have := hp i
    split_ifs <;> omega
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  unfold Positions
  rw [Fintype.card_sum, Fintype.card_subtype]
  simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, sum_boole,
    ← mul_sum, Nat.cast_id] using ht

/-- Tensor product dimension estimate, including an empty chart. This is
the same argument as the private helper in UnionCycleStratumCharts. -/
private theorem tensor_bound (A B : Type) [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] :
    ringKrullDim (A ⊗[ℂ] B) ≤ ringKrullDim A + ringKrullDim B := by
  rcases subsingleton_or_nontrivial (A ⊗[ℂ] B) with h | h
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · let := (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toRingHom.domain_nontrivial
    let := (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toRingHom.domain_nontrivial
    exact (Geo.KrullAux.ringKrullDim_tensorProduct ℂ A B).le

/-- Dimension bound for the parameter chart of a pair of endpoints.
Only the punctual dimension estimate, proved in UnionPunctualDimension,
is used for the two punctual factors. -/
theorem chart_bound (μ ρ : Fin n → YoungDiagram) (b : Fin n → ℕ)
    (hs : ∀ i, (ρ i).size = (μ i).size + b i) (hp : ∀ i, 0 < (ρ i).size) :
    ringKrullDim (Chart μ ρ b) ≤
      ((2 * (∑ i, (μ i).size) + ∑ i, b i - #{i | 0 < (μ i).size ∧ 0 < b i} : ℕ) :
        WithBot ℕ∞) := by
  have h (γ : Fin n → YoungDiagram) : ringKrullDim (punctualProductChart γ) ≤
      ((∑ i, ((γ i).size - 1) : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_sum]
    exact (ringKrullDim_punctualProductChart_le γ).trans
      (sum_le_sum fun i _ => ringKrullDim_punctualChart_le_pred _)
  let A := punctualProductChart μ
  let B := punctualProductChart ρ
  let : Algebra.FiniteType ℂ (A ⊗[ℂ] B) := Algebra.FiniteType.trans (S := A)
    inferInstance inferInstance
  have ht := tensor_bound (MvPolynomial (Positions b) ℂ) (A ⊗[ℂ] B)
  rw [Geo.KrullAux.ringKrullDim_mvPolynomial_field, Nat.card_eq_fintype_card] at ht
  have hc := parameter_count (fun i => (μ i).size) b (fun i => (hs i) ▸ hp i)
  simp only [← hs] at hc
  rw [← hc, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_add]
  exact ht.trans (add_le_add_right ((tensor_bound A B).trans (add_le_add (h μ) (h ρ))) _)

/-- Every shared-support parameter chart has dimension below 2m+k. -/
theorem shared_lt (μ ρ : Fin n → YoungDiagram) (b : Fin n → ℕ)
    (hs : ∀ i, (ρ i).size = (μ i).size + b i) (hp : ∀ i, 0 < (ρ i).size)
    (hc : ∃ i, 0 < (μ i).size ∧ 0 < b i) :
    ringKrullDim (Chart μ ρ b) <
      ((2 * (∑ i, (μ i).size) + ∑ i, b i : ℕ) : WithBot ℕ∞) := by
  refine (chart_bound μ ρ b hs hp).trans_lt (Nat.cast_lt.mpr ?_)
  obtain ⟨i,ha,hb⟩ := hc
  have hx : 0 < #{j | 0 < (μ j).size ∧ 0 < b j} :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ha, hb⟩⟩
  have hy := hb.trans_le (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i))
  omega

end UnionCorr.Horizontal
