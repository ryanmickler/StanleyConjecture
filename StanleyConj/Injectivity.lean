import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import StanleyConj.SymFun

/-!
# The evaluation into `N` variables is injective in degrees `n ≤ N`

`SymFun.toPoly_injective_of_homogeneous`: for homogeneous `f, g` of degree `n ≤ N`,
`toPoly N f = toPoly N g` implies `f = g`.

Proof. `SymFun.eFun k` is the elementary symmetric function `e_k`, defined inside
`F[p_1, p_2, …]` by Newton's identity `k e_k = (-1)^{k+1} Σ_{a+b=k, a<k} (-1)^a e_a p_b`
(Macdonald I (2.11')). Let `Ψ : F[E_1, …, E_N] → F[p_1, p_2, …]` send `E_i` to `e_i`. Then
`toPoly N ∘ Ψ` is the map `E_i ↦ e_i(x_1, …, x_N)`, which is injective by the fundamental
theorem of symmetric polynomials (Mathlib's `esymmAlgHom_injective`). By Newton's identity
again, `p_k` lies in the range of `Ψ` for `k ≤ N`. A homogeneous `f` of degree `n ≤ N` is a
polynomial in `p_1, …, p_n`, so `f = Ψ(g)`, and `toPoly N f = 0` gives `g = 0`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): I (2.11'),
p. 23 (Newton's identity). The injectivity is proved here from Mathlib's fundamental theorem of
symmetric polynomials.
-/

open MvPolynomial Finset

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-- `p_m` for `m : ℕ`, with the value `0` at `m = 0`. -/
def pNat (m : ℕ) : SymFun F := if h : 0 < m then p ⟨m, h⟩ else 0

theorem toPoly_pNat (N : ℕ) {m : ℕ} (hm : 0 < m) :
    toPoly N (pNat m : SymFun F) = psum (Fin N) F m := by
  simp only [pNat, hm, dite_true, p, toPoly]
  exact aeval_X _ _

/-- The elementary symmetric function `e_k` in `F[p_1, p_2, …]`, by Newton's identity
`k e_k = (-1)^{k+1} Σ_{a+b=k, a<k} (-1)^a e_a p_b` and `e_0 = 1`. -/
def eFun (k : ℕ) : SymFun F :=
  if k = 0 then 1 else ((k : F)⁻¹) • ((-1) ^ (k + 1) *
    ∑ a ∈ ((antidiagonal k).filter fun a => a.1 < k).attach,
      (-1) ^ a.1.1 * eFun a.1.1 * pNat a.1.2)
termination_by k
decreasing_by
  exact (Finset.mem_filter.1 a.2).2

/-- `e_0 = 1`. -/
theorem eFun_zero : (eFun 0 : SymFun F) = 1 := by
  rw [eFun, if_pos rfl]

/-- Newton's identity (Macdonald I (2.11'), p. 23) for `k ≠ 0`:
`e_k = k⁻¹ (-1)^{k+1} Σ_{a+b=k, a<k} (-1)^a e_a p_b`, with `p_0 = 0`. -/
theorem eFun_eq {k : ℕ} (hk : k ≠ 0) :
    (eFun k : SymFun F) = ((k : F)⁻¹) • ((-1) ^ (k + 1) *
      ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k), (-1) ^ a.1 * eFun a.1 * pNat a.2) := by
  rw [eFun, if_neg hk]
  congr 2
  exact Finset.sum_attach _ (fun a : ℕ × ℕ => ((-1) ^ a.1 * eFun a.1 * pNat a.2 : SymFun F))

/-- `e_k` evaluates to the elementary symmetric polynomial `e_k(x_1, …, x_N)`. -/
theorem toPoly_eFun [CharZero F] (N k : ℕ) :
    toPoly N (eFun k : SymFun F) = esymm (Fin N) F k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [eFun_zero, map_one, esymm_zero]
    · have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      have hsum : ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
          toPoly N ((-1) ^ a.1 * eFun a.1 * pNat a.2 : SymFun F) =
          ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
            (-1) ^ a.1 * esymm (Fin N) F a.1 * psum (Fin N) F a.2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 ha
        have hadd := Finset.mem_antidiagonal.1 hmem
        rw [map_mul, map_mul, map_pow, map_neg, map_one, ih a.1 hlt,
          toPoly_pNat N (by omega)]
      rw [eFun_eq hk.ne', map_smul, map_mul, map_sum, hsum, map_pow, map_neg, map_one,
        ← mul_esymm_eq_sum, show ((k : MvPolynomial (Fin N) F)) = C (k : F) from
          (map_natCast C k).symm, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hk0,
        C_1, one_mul]

/-- The map `E_i ↦ e_{i+1}` from `F[E_1, …, E_N]` (variables numbered from `0`). -/
def eAlgHom (N : ℕ) : MvPolynomial (Fin N) F →ₐ[F] SymFun F :=
  aeval fun i => eFun ((i : ℕ) + 1)

/-- The map `E_i ↦ e_{i+1}` followed by the evaluation into `N` variables is the map
`E_i ↦ e_{i+1}(x_1, …, x_N)` of Mathlib (`esymmAlgHom`) into the symmetric polynomials. -/
theorem toPoly_comp_eAlgHom [CharZero F] (N : ℕ) :
    (toPoly N).comp (eAlgHom N) =
      (symmetricSubalgebra (Fin N) F).val.comp (esymmAlgHom (Fin N) F N) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [eAlgHom, esymmAlgHom, toPoly_eFun]

theorem eFun_mem_range [CharZero F] (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    (eFun j : SymFun F) ∈ (eAlgHom N).range := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [eFun_zero]
    exact one_mem _
  · refine ⟨X ⟨j - 1, by omega⟩, ?_⟩
    show eAlgHom N (X ⟨j - 1, by omega⟩) = eFun j
    rw [eAlgHom, aeval_X]
    show eFun (j - 1 + 1) = eFun j
    congr 1
    omega

/-- `p_k` lies in the range of `E_i ↦ e_{i+1}` for `1 ≤ k ≤ N`. -/
theorem pNat_mem_range [CharZero F] (N : ℕ) :
    ∀ k, 0 < k → k ≤ N → (pNat k : SymFun F) ∈ (eAlgHom N).range := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hkN
    have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    set s := (antidiagonal k).filter (fun a => a.1 < k) with hs
    let g : ℕ × ℕ → SymFun F := fun a => (-1) ^ a.1 * eFun a.1 * pNat a.2
    have h0k : ((0 : ℕ), k) ∈ s := by
      rw [hs, Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by simp, hk⟩
    have hS : ∑ a ∈ s, g a = pNat k + ∑ a ∈ s.erase (0, k), g a := by
      rw [← Finset.add_sum_erase s g h0k]
      simp [g, eFun_zero]
    have key : (pNat k : SymFun F) =
        (-1) ^ (k + 1) * ((k : F) • eFun k) - ∑ a ∈ s.erase (0, k), g a := by
      rw [eFun_eq hk.ne', smul_smul, mul_inv_cancel₀ hk0, one_smul, ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      change pNat k = ∑ a ∈ s, g a - ∑ a ∈ s.erase (0, k), g a
      rw [hS]
      ring
    rw [key]
    refine sub_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (Subalgebra.smul_mem _ (eFun_mem_range N hkN) _)) (sum_mem fun a ha => ?_)
    obtain ⟨hne, ha'⟩ := Finset.mem_erase.1 ha
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 ha'
    have hadd := Finset.mem_antidiagonal.1 hmem
    have ha1 : a.1 ≠ 0 := by
      intro h0
      apply hne
      ext
      · exact h0
      · simp only
        omega
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (eFun_mem_range N (by omega)))
      (ih a.2 (by omega) (by omega) (by omega))

/-- A homogeneous symmetric function of degree `n ≤ N` lies in the range of `E_i ↦ e_{i+1}`. -/
theorem mem_range_of_homogeneous [CharZero F] {N n : ℕ} (hn : n ≤ N) {f : SymFun F}
    (hf : IsHomogeneous f n) : f ∈ (eAlgHom N).range := by
  rw [f.as_sum]
  refine sum_mem fun ρ hρ => ?_
  rw [monomial_eq]
  refine mul_mem (by rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _) ?_
  simp only [Finsupp.prod]
  refine prod_mem fun k hk => pow_mem ?_ _
  have hw : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = n := hf (mem_support_iff.1 hρ)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  have h1 : ρ k • (k : ℕ) ≤ n := by
    rw [← hw]
    exact Finset.single_le_sum (f := fun i => ρ i • (i : ℕ)) (fun _ _ => Nat.zero_le _) hk
  have h2 : (k : ℕ) ≤ n := by
    have hρk : 0 < ρ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hk)
    rw [smul_eq_mul] at h1
    exact le_trans (Nat.le_mul_of_pos_left _ hρk) h1
  have hX : (X k : SymFun F) = pNat k := by
    simp only [pNat, dif_pos k.pos, p]
    rfl
  rw [hX]
  exact pNat_mem_range N k k.pos (h2.trans hn)

/-- A homogeneous symmetric function of degree `n ≤ N` whose evaluation into `N` variables is `0`
is `0`. -/
theorem toPoly_eq_zero_of_homogeneous [CharZero F] {N n : ℕ} (hn : n ≤ N) {f : SymFun F}
    (hf : IsHomogeneous f n) (h : toPoly N f = 0) : f = 0 := by
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 (mem_range_of_homogeneous hn hf)
  have h2 : ((symmetricSubalgebra (Fin N) F).val.comp (esymmAlgHom (Fin N) F N)) g = 0 := by
    rw [← toPoly_comp_eAlgHom]
    exact h
  have h3 : esymmAlgHom (Fin N) F N g = 0 := by
    simpa using h2
  have h4 : g = 0 := esymmAlgHom_injective (σ := Fin N) (R := F) (n := N) (by simp)
    (h3.trans (map_zero _).symm)
  rw [h4, map_zero]

/-- On homogeneous symmetric functions of degree `n ≤ N`, the evaluation into `N` variables
is injective. -/
theorem toPoly_injective_of_homogeneous [CharZero F] {N n : ℕ} (hn : n ≤ N)
    {f g : SymFun F} (hf : IsHomogeneous f n) (hg : IsHomogeneous g n)
    (h : toPoly N f = toPoly N g) : f = g := by
  have hfg : IsHomogeneous (f - g) n :=
    (weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) n).sub_mem hf hg
  exact sub_eq_zero.1 (toPoly_eq_zero_of_homogeneous hn hfg (by rw [map_sub, h, sub_self]))

end SymFun
