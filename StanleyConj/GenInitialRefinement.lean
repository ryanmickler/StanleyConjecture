import StanleyConj.UnionKPolyRegrade
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Refining a weight initial ideal

For fixed nonnegative weights `u` and `v`, the initial ideal of the `u`-initial
ideal at `v` is the initial ideal at `N • u + v` for all sufficiently large
integers `N`. This is the nonnegative-weight version (with lowest initial
degree) of the perturbation identity of Sturmfels, *Groebner Bases and Convex
Polytopes* (AMS, University Lecture Series 8, 1996), Proposition 1.13, p. 6.

The proof uses finitely many homogeneous lifts of generators of the iterated
initial ideal and Hilbert function preservation. It does not formalize the
polyhedral structure of the Groebner fan.
-/

open MvPolynomial

namespace Geo

section

variable {σ G : Type*}

private theorem initForm_eq_of_minimum {ω : σ → ℕ} {f : MvPolynomial σ ℂ}
    {a : σ →₀ ℕ} (ha : a ∈ f.support)
    (h : ∀ b ∈ f.support, Finsupp.weight ω a ≤ Finsupp.weight ω b) :
    initForm ω f = weightedHomogeneousComponent ω (Finsupp.weight ω a) f := by
  classical
  apply initForm_eq_of
  · intro he
    have hc := congrArg (coeff a) he
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, coeff_zero] at hc
    exact (mem_support_iff.1 ha) hc
  · intro j hj
    ext b
    by_cases hb : b ∈ f.support
    · have hne : Finsupp.weight ω b ≠ j := ne_of_gt (lt_of_lt_of_le hj (h b hb))
      simp [coeff_weightedHomogeneousComponent, hne]
    · simp [coeff_weightedHomogeneousComponent, notMem_support_iff.1 hb]

private theorem exists_minimum_weight (ω : σ → ℕ) {f : MvPolynomial σ ℂ} (hf : f ≠ 0) :
    ∃ a ∈ f.support, ∀ b ∈ f.support, Finsupp.weight ω a ≤ Finsupp.weight ω b :=
  Finset.exists_min_image _ _ (support_nonempty.mpr hf)

private theorem initForm_refine_at {u v : σ → ℕ} (f : MvPolynomial σ ℂ) :
    ∃ B : ℕ, ∀ N ≥ B,
      initForm (fun k => N * u k + v k) f = initForm v (initForm u f) := by
  classical
  by_cases hf : f = 0
  · exact ⟨0, fun _ _ => by simp [hf, initForm_zero]⟩
  obtain ⟨a, ha, ha_min⟩ := exists_minimum_weight u hf
  let i := Finsupp.weight u a
  have hu : initForm u f = weightedHomogeneousComponent u i f := initForm_eq_of_minimum ha ha_min
  have hnonzero : initForm u f ≠ 0 := by
    rw [hu]
    intro hz
    have hc := congrArg (coeff a) hz
    exact (mem_support_iff.1 ha) (by simpa [coeff_weightedHomogeneousComponent, i] using hc)
  obtain ⟨b, hb, hb_min⟩ := exists_minimum_weight v hnonzero
  let j := Finsupp.weight v b
  have hs (d : σ →₀ ℕ) : d ∈ (initForm u f).support ↔
      d ∈ f.support ∧ Finsupp.weight u d = i := by
    rw [hu, support_weightedHomogeneousComponent, Finset.mem_filter]
  obtain ⟨hbf, hbu⟩ := (hs b).1 hb
  refine ⟨j + 1, fun N hN => ?_⟩
  have hwt (d : σ →₀ ℕ) :
      Finsupp.weight (fun k => N * u k + v k) d =
        N * Finsupp.weight u d + Finsupp.weight v d := by
    simp [Finsupp.weight_apply, smul_eq_mul, mul_add, Finsupp.mul_sum, mul_left_comm]
  have hlt (d : σ →₀ ℕ) (hd : i < Finsupp.weight u d) :
      N * i + j < N * Finsupp.weight u d + Finsupp.weight v d := by
    have hc := Nat.mul_le_mul_left N hd
    rw [Nat.mul_succ] at hc
    omega
  have hm (d : σ →₀ ℕ) (hd : d ∈ f.support) :
      Finsupp.weight (fun k => N * u k + v k) b ≤
        Finsupp.weight (fun k => N * u k + v k) d := by
    rw [hwt, hwt, hbu]
    rcases lt_or_eq_of_le (ha_min d hd) with h | h
    · exact (hlt d h).le
    · rw [← h]
      exact Nat.add_le_add_left (hb_min d ((hs d).2 ⟨hd, h.symm⟩)) _
  rw [initForm_eq_of_minimum hbf hm, initForm_eq_of_minimum hb hb_min]
  ext d
  rw [hu]
  simp only [coeff_weightedHomogeneousComponent, hwt, hbu]
  by_cases hd : d ∈ f.support
  · rcases lt_or_eq_of_le (show i ≤ Finsupp.weight u d from ha_min d hd) with h | h
    · rw [if_neg (hlt d h).ne', if_neg h.ne']
      split_ifs <;> rfl
    · simp [← h]
  · simp [notMem_support_iff.1 hd]

private theorem initForm_mem_initIdeal_of_homogeneous (w : σ → G →₀ ℤ) (u : σ → ℕ)
    (I : Ideal (MvPolynomial σ ℂ)) {f : MvPolynomial σ ℂ} (hf : f ∈ I)
    {γ : G →₀ ℤ} (hfγ : f ∈ gradedPiece w γ) :
    initForm u f ∈ initIdeal w u I :=
  Submodule.subset_span ⟨f, hf, γ, hfγ, rfl⟩

private theorem exists_lift_of_component (w : σ → G →₀ ℤ) (u : σ → ℕ)
    (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) (d : ℕ)
    {g : MvPolynomial σ ℂ} (hg : g ∈ Submodule.span ℂ
      (initForm u '' (I.restrictScalars ℂ ⊓ gradedPiece w γ :
        Submodule ℂ (MvPolynomial σ ℂ)))) :
    ∃ f ∈ I, f ∈ gradedPiece w γ ∧
      weightedHomogeneousComponent u d g = weightedHomogeneousComponent u d f ∧
      ∀ k < d, weightedHomogeneousComponent u k f = 0 := by
  classical
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, ⟨hf, hfγ⟩, rfl⟩ := hg
    let k := (omegaLift u f).natTrailingDegree
    have hc := weightedHomogeneousComponent_of_mem
      (weightedHomogeneousComponent_mem u f k) (m := d) (n := k)
    by_cases h : k = d
    · refine ⟨f, hf, hfγ, ?_, fun j hj => ?_⟩
      · rw [initForm_eq_component]
        change weightedHomogeneousComponent u d (weightedHomogeneousComponent u k f) = _
        exact hc.trans ((if_pos h.symm).trans (congrArg (fun k =>
          weightedHomogeneousComponent u k f) h))
      · rw [← coeff_omegaLift u f j]
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (show j < k from h.symm ▸ hj)
    · refine ⟨0, zero_mem _, zero_mem _, ?_, fun j _ => map_zero _⟩
      simpa [initForm_eq_component, k, h, Ne.symm h] using hc
  | zero => exact ⟨0, zero_mem _, zero_mem _, rfl, fun _ _ => map_zero _⟩
  | add g h _ _ hg hh =>
    obtain ⟨f, hf, hfγ, he, hlt⟩ := hg
    obtain ⟨p, hp, hpγ, he', hlt'⟩ := hh
    exact ⟨f + p, add_mem hf hp, add_mem hfγ hpγ,
      by simp only [map_add, he, he'], fun k hk => by simp [hlt k hk, hlt' k hk]⟩
  | smul a g _ hg =>
    obtain ⟨f, hf, hfγ, he, hlt⟩ := hg
    exact ⟨a • f, Submodule.smul_mem (I.restrictScalars ℂ) a hf, Submodule.smul_mem _ a hfγ,
      by simp only [map_smul, he], fun k hk => by simp [hlt k hk]⟩

private theorem iterated_le_span (w : σ → G →₀ ℤ) (u v : σ → ℕ)
    (I : Ideal (MvPolynomial σ ℂ)) :
    initIdeal w v (initIdeal w u I) ≤ Ideal.span
      {g | ∃ f ∈ I, ∃ γ, f ∈ gradedPiece w γ ∧ g = initForm v (initForm u f)} := by
  classical
  let J := Ideal.span {g | ∃ f ∈ I, ∃ γ, f ∈ gradedPiece w γ ∧ g = initForm v (initForm u f)}
  change Submodule.span ℂ (initSet w v (initIdeal w u I)) ≤ J.restrictScalars ℂ
  apply Submodule.span_le.mpr
  rintro _ ⟨h, hh, γ, hhγ, rfl⟩
  let e := (omegaLift v h).natTrailingDegree
  generalize hp : initForm v h = p
  rw [← finsum_weightedHomogeneousComponent u p,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
  apply Submodule.sum_mem
  rw [← hp]
  intro d _
  have hc (j : ℕ) :
      weightedHomogeneousComponent u d (weightedHomogeneousComponent v j h) =
        weightedHomogeneousComponent v j (weightedHomogeneousComponent u d h) := by
    ext a
    simp only [coeff_weightedHomogeneousComponent]
    split_ifs <;> rfl
  rw [initForm_eq_component, hc e]
  by_cases hz : weightedHomogeneousComponent v e (weightedHomogeneousComponent u d h) = 0
  · rw [hz]; exact zero_mem _
  have hne : weightedHomogeneousComponent u d h ≠ 0 := fun he => hz (by rw [he, map_zero])
  have hlow (j : ℕ) (hj : j < e) :
      weightedHomogeneousComponent v j (weightedHomogeneousComponent u d h) = 0 := by
    rw [← hc, ← coeff_omegaLift v h j,
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  rw [← initForm_eq_of v _ e hz hlow]
  have hspan := comp_mem_span_initForm w u I γ h hh
  rw [weightedHomogeneousComponent_of_mem hhγ, if_pos rfl] at hspan
  obtain ⟨f, hf, hfγ, he, hlt⟩ := exists_lift_of_component w u I γ d hspan
  rw [he, ← initForm_eq_of u f d (he ▸ hne) hlt]
  exact Ideal.subset_span ⟨f, hf, γ, hfγ, rfl⟩

private theorem ideal_eq_of_le_of_hilb_eq [Fintype σ] (w : σ → G →₀ ℤ)
    (hw : IsPositiveGrading w) {I J : Ideal (MvPolynomial σ ℂ)} (hIJ : I ≤ J)
    (hJ : IsHomogeneousIdeal w J) (h : hilb w I = hilb w J) : I = J := by
  apply le_antisymm hIJ
  intro f hf
  apply KTheory.mem_of_components w (I.restrictScalars ℂ)
  intro γ
  have := finiteDimensional_gradedPiece w hw γ
  let V := gradedPiece w γ
  let A := (I.restrictScalars ℂ).comap V.subtype
  let B := (J.restrictScalars ℂ).comap V.subtype
  have hab : A ≤ B := fun _ hx => hIJ hx
  have hdim : Module.finrank ℂ A = Module.finrank ℂ B := by
    have ha := Submodule.finrank_quotient_add_finrank A
    have hb := Submodule.finrank_quotient_add_finrank B
    have he := congrFun h γ
    change Module.finrank ℂ (V ⧸ A) = Module.finrank ℂ (V ⧸ B) at he
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hab hdim
  let c : V := ⟨weightedHomogeneousComponent w γ f, weightedHomogeneousComponent_mem w f γ⟩
  have hc : c ∈ B := hJ f hf γ
  exact (show c ∈ A from heq.symm ▸ hc)

/-- A homogeneous ideal contained in an initial ideal is that initial ideal
if it has the Hilbert function of the original ideal. -/
theorem eq_initIdeal_of_le_of_hilb_eq [Fintype σ] (w : σ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (u : σ → ℕ) {I J : Ideal (MvPolynomial σ ℂ)}
    (hle : J ≤ initIdeal w u I) (h : hilb w J = hilb w I) :
    J = initIdeal w u I := by
  apply ideal_eq_of_le_of_hilb_eq w hw hle (UnionCorr.StairTC.isHomogeneousIdeal_initIdeal _ _ _)
  rwa [UnionCorr.StairTC.hilb_initIdeal w hw]

/-- If initial forms of homogeneous lifts generate one weight initial ideal,
then keeping those same initial forms preserves the ideal. -/
theorem initIdeal_eq_of_same_generators [Fintype σ] {ι : Type*} (w : σ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (I : Ideal (MvPolynomial σ ℂ)) (u v : σ → ℕ)
    (f : ι → MvPolynomial σ ℂ) (hf : ∀ i, f i ∈ I ∧ ∃ γ, f i ∈ gradedPiece w γ)
    (hspan : Ideal.span (Set.range fun i => initForm u (f i)) = initIdeal w u I)
    (hform : ∀ i, initForm v (f i) = initForm u (f i)) :
    initIdeal w v I = initIdeal w u I := by
  symm
  apply eq_initIdeal_of_le_of_hilb_eq w hw
  · rw [← hspan]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨hi, γ, hγ⟩ := hf i
    change initForm u (f i) ∈ initIdeal w v I
    rw [← hform i]
    exact initForm_mem_initIdeal_of_homogeneous w v I hi hγ
  · exact UnionCorr.StairTC.hilb_initIdeal w hw u I

/-- Sturmfels, *Groebner Bases and Convex Polytopes* (1996), Proposition 1.13, p. 6, for
nonnegative weights and lowest initial degree: refining `u` by `v` is the
single degeneration with weights `N * u + v` for all sufficiently large `N`. -/
theorem initIdeal_refine_eventually [Fintype σ] (w : σ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (u v : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ)) :
    ∃ B : ℕ, ∀ N ≥ B,
      initIdeal w (fun k => N * u k + v k) I = initIdeal w v (initIdeal w u I) := by
  classical
  let S : Set (MvPolynomial σ ℂ) :=
    {g | ∃ f ∈ I, ∃ γ, f ∈ gradedPiece w γ ∧ g = initForm v (initForm u f)}
  have hs : Ideal.span S = initIdeal w v (initIdeal w u I) := by
    apply le_antisymm _ (iterated_le_span w u v I)
    apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, γ, hfγ, rfl⟩
    exact initForm_mem_initIdeal_of_homogeneous w v _
      (initForm_mem_initIdeal_of_homogeneous w u I hf hfγ) (initForm_mem_gradedPiece u w γ hfγ)
  let J := Ideal.span S
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian J)
  have hl (g : T) : ∃ B : ℕ, ∀ N ≥ B, (g : MvPolynomial σ ℂ) ∈ initIdeal w (fun k => N * u k + v k) I := by
    obtain ⟨f, hf, γ, hfγ, he⟩ := hTS g.property
    obtain ⟨B, hB⟩ := initForm_refine_at (u := u) (v := v) f
    exact ⟨B, fun N hN => (he.trans (hB N hN).symm).symm ▸
      initForm_mem_initIdeal_of_homogeneous w _ I hf hfγ⟩
  choose bound hbound using hl
  refine ⟨Finset.univ.sup bound, fun N hN => ?_⟩
  have hle : initIdeal w v (initIdeal w u I) ≤ initIdeal w (fun k => N * u k + v k) I := by
    rw [← hs]
    change (Submodule.span _ S : Ideal _) ≤ _
    rw [hT]
    exact Ideal.span_le.mpr fun g hg => hbound ⟨g, hg⟩ _ ((Finset.le_sup
      (f := bound) (Finset.mem_univ ⟨g, hg⟩)).trans hN)
  symm
  apply eq_initIdeal_of_le_of_hilb_eq w hw _ hle
  simp only [UnionCorr.StairTC.hilb_initIdeal w hw]

end

end Geo
