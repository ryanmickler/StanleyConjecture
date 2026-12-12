import StanleyConj.SchurComparison

/-!
# Degrees of `h_n` and `s_λ`, and Littlewood–Richardson coefficients between different degrees

The grading of `SymFun` gives the power sum `p_k` weight `k` (`SymFun.IsHomogeneous`). This file
shows that `h_n` and `s_λ` are homogeneous, that the Hall and Jack forms pair different degrees to
`0`, and that the Schur Littlewood–Richardson coefficient `c^λ_{μν} = ⟨s_μ s_ν, s_λ⟩` (`lrCoeff`,
`Schur.lean`) is `0` unless `|μ| + |ν| = |λ|`. The last step uses `lrCoeff_eq_hallForm`.

* `SymFun.isHomogeneous_hFun`: `h_n` is homogeneous of degree `n`.
* `SymFun.isHomogeneous_schur`: `s_λ` is homogeneous of degree `|λ|`.
* `SymFun.diagForm_eq_zero_of_isHomogeneous`: a diagonal form pairs homogeneous symmetric
  functions of different degrees to `0`.
* `lrCoeff_ne_zero_size`: if `c^λ_{μν} ≠ 0` then `|μ| + |ν| = |λ|`.
-/

open MvPolynomial

noncomputable section

namespace YoungDiagram

/-- `|μ| = μ_1 + ⋯ + μ_{ℓ(μ)}`. -/
theorem size_eq_sum_rowLen (μ : YoungDiagram) :
    μ.size = ∑ i ∈ Finset.range μ.length, μ.rowLen i := by
  classical
  unfold size length
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (μ.colLen 0))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [μ.rowLen_eq_card]
    rfl
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_range, ← mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le c.2) (Finset.mem_coe.1 hc)

end YoungDiagram

namespace SymFun

variable {F : Type*} [Field F]

/-- `h_n` is homogeneous of degree `n`. -/
theorem isHomogeneous_hFun (n : ℕ) : IsHomogeneous (hFun n : SymFun F) n := by
  unfold IsHomogeneous
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [hFun]
      exact isWeightedHomogeneous_one F _
    | succ n =>
      rw [hFun]
      have hsum : IsWeightedHomogeneous (fun k : ℕ+ => (k : ℕ))
          (∑ r : Fin (n + 1), p (Nat.succPNat r) * hFun (n - r) : SymFun F) (n + 1) := by
        refine IsWeightedHomogeneous.sum _ _ _ fun r _ => ?_
        have h1 := (isWeightedHomogeneous_X F (fun k : ℕ+ => (k : ℕ)) (Nat.succPNat r)).mul
          (ih (n - r) (by omega))
        have hdeg : ((Nat.succPNat (r : ℕ) : ℕ+) : ℕ) + (n - r) = n + 1 := by
          simp only [Nat.succPNat_coe]
          omega
        rw [hdeg] at h1
        exact h1
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hsum))

/-- The complete homogeneous symmetric function `h_k` of a negative integer index `k` is `0`. -/
theorem hInt_of_neg {k : ℤ} (hk : k < 0) : (hInt k : SymFun F) = 0 := by
  rw [hInt, if_pos hk]

theorem isHomogeneous_hInt {k : ℤ} (hk : 0 ≤ k) : IsHomogeneous (hInt k : SymFun F) k.toNat := by
  rw [hInt, if_neg (by omega)]
  exact isHomogeneous_hFun _

/-- `s_λ` is homogeneous of degree `|λ|`. -/
theorem isHomogeneous_schur (lam : YoungDiagram) :
    IsHomogeneous (schur lam : SymFun F) lam.size := by
  unfold schur
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (zsmul_mem ?_ _)
  rw [mem_weightedHomogeneousSubmodule]
  by_cases hneg : ∃ i : Fin lam.length,
      (lam.rowLen (σ i) : ℤ) - ((σ i : ℕ) : ℤ) + ((i : ℕ) : ℤ) < 0
  · obtain ⟨i, hi⟩ := hneg
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [Matrix.of_apply] using hInt_of_neg hi)]
    exact isWeightedHomogeneous_zero F _ _
  · push_neg at hneg
    have hprod := IsWeightedHomogeneous.prod (Finset.univ : Finset (Fin lam.length))
      (fun j => Matrix.of (fun i j : Fin lam.length => (hInt ((lam.rowLen i : ℤ) - i + j) :
        SymFun F)) (σ j) j)
      (fun j => ((lam.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + ((j : ℕ) : ℤ)).toNat)
      (w := fun k : ℕ+ => (k : ℕ))
      (fun j _ => by
        simpa [Matrix.of_apply, SymFun.IsHomogeneous] using isHomogeneous_hInt (F := F) (hneg j))
    have hdeg : (∑ j ∈ (Finset.univ : Finset (Fin lam.length)),
        ((lam.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + ((j : ℕ) : ℤ)).toNat) = lam.size := by
      have h1 : ((∑ j : Fin lam.length,
          ((lam.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + ((j : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
          ∑ j : Fin lam.length, ((lam.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + ((j : ℕ) : ℤ)) := by
        push_cast
        exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (hneg j)
      have e1 : ∑ j : Fin lam.length, (lam.rowLen (σ j) : ℤ) =
          ∑ j : Fin lam.length, (lam.rowLen j : ℤ) :=
        Equiv.sum_comp σ (fun j : Fin lam.length => (lam.rowLen j : ℤ))
      have e2 : ∑ j : Fin lam.length, ((σ j : ℕ) : ℤ) = ∑ j : Fin lam.length, ((j : ℕ) : ℤ) :=
        Equiv.sum_comp σ (fun j : Fin lam.length => ((j : ℕ) : ℤ))
      have h2 : ∑ j : Fin lam.length,
          ((lam.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + ((j : ℕ) : ℤ)) =
          ∑ j : Fin lam.length, (lam.rowLen j : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2]
        ring
      have h3 : (lam.size : ℤ) = ∑ j : Fin lam.length, (lam.rowLen j : ℤ) := by
        rw [YoungDiagram.size_eq_sum_rowLen, ← Fin.sum_univ_eq_sum_range]
        push_cast
        rfl
      omega
    rw [hdeg] at hprod
    exact hprod

/-- A diagonal form pairs homogeneous symmetric functions of different degrees to `0`. -/
theorem diagForm_eq_zero_of_isHomogeneous (w : PowType → F) {f g : SymFun F} {a b : ℕ}
    (hf : IsHomogeneous f a) (hg : IsHomogeneous g b) (hab : a ≠ b) : diagForm w f g = 0 := by
  unfold diagForm
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  have hρa : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = a := hf (mem_support_iff.1 hρ)
  rw [IsWeightedHomogeneous.coeff_eq_zero hg ρ (by rw [hρa]; exact hab), mul_zero, zero_mul]

end SymFun

open SymFun in
/-- If `c^λ_{μν} ≠ 0` then `|μ| + |ν| = |λ|`. -/
theorem lrCoeff_ne_zero_size {μ ν lam : YoungDiagram} (h : lrCoeff μ ν lam ≠ 0) :
    μ.size + ν.size = lam.size := by
  by_contra hne
  apply h
  rw [lrCoeff_eq_hallForm, hallForm]
  exact diagForm_eq_zero_of_isHomogeneous _
    (IsWeightedHomogeneous.mul (isHomogeneous_schur μ) (isHomogeneous_schur ν))
    (isHomogeneous_schur lam) hne
