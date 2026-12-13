import StanleyConj.Monomial
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Uniqueness of the family characterized by Macdonald VI (4.7)

`SymFun.IsOrthoTriangular.unique`: over a field of characteristic `0`, if the diagonal form
`diagForm w` is anisotropic (`⟨f, f⟩ = 0` only for `f = 0`), then at most one family satisfies
`IsOrthoTriangular (diagForm w)`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (4.7),
pp. 322–323, the uniqueness part of the proof.

Proof (the argument of Macdonald VI (4.7)). Induction on `λ` along strict dominance, measured by
`YoungDiagram.domMeasure`. With `P_μ = P'_μ` for all `μ < λ`, the difference
`D = P_λ - P'_λ` has nonzero `m_μ`-coefficients only for `μ < λ`, so `D` is a combination of the
`P_μ` with `μ < λ` (`SymFun.mem_span_of_monCoeff`). It is orthogonal to each of them, so
`⟨D, D⟩ = 0` and `D = 0`.
-/

open MvPolynomial

noncomputable section

namespace YoungDiagram

/-- The dominance order is reflexive: `μ ≤ μ`. -/
theorem DomLE.refl (μ : YoungDiagram) : μ.DomLE μ := ⟨rfl, fun _ => le_rfl⟩

/-- The dominance order is transitive: `μ ≤ ν` and `ν ≤ λ` give `μ ≤ λ`. -/
theorem DomLE.trans {μ ν lam : YoungDiagram} (h1 : μ.DomLE ν) (h2 : ν.DomLE lam) :
    μ.DomLE lam :=
  ⟨h1.1.trans h2.1, fun k => (h1.2 k).trans (h2.2 k)⟩

/-- The length of a partition is at most its size: `ℓ(μ) ≤ |μ|`. -/
theorem length_le_size (μ : YoungDiagram) : μ.length ≤ μ.size := by
  unfold length size
  rw [colLen_eq_card]
  exact Finset.card_filter_le _ _

/-- `Σ_{k ≤ |μ|} (μ_1 + ⋯ + μ_k)`. It strictly increases along strict dominance
(`YoungDiagram.domMeasure_lt`). -/
def domMeasure (μ : YoungDiagram) : ℕ :=
  ∑ k ∈ Finset.range (μ.size + 1), ∑ i ∈ Finset.range k, μ.rowLen i

theorem eq_of_partialSums_eq {μ ν : YoungDiagram} (hs : μ.size = ν.size)
    (h : ∀ k ≤ μ.size, ∑ i ∈ Finset.range k, μ.rowLen i = ∑ i ∈ Finset.range k, ν.rowLen i) :
    μ = ν := by
  have hrow : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    by_cases hi : i < μ.size
    · have h1 := h (i + 1) (by omega)
      have h0 := h i (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
      omega
    · push_neg at hi
      rw [rowLen_eq_zero_of_length_le ((length_le_size μ).trans hi),
        rowLen_eq_zero_of_length_le ((length_le_size ν).trans (hs ▸ hi))]
  ext ⟨i, j⟩
  show (i, j) ∈ μ ↔ (i, j) ∈ ν
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow]

/-- If `μ ≤ ν` in the dominance order and `μ ≠ ν`, then `domMeasure μ < domMeasure ν`. -/
theorem domMeasure_lt {μ ν : YoungDiagram} (h : μ.DomLE ν) (hne : μ ≠ ν) :
    μ.domMeasure < ν.domMeasure := by
  unfold domMeasure
  rw [h.1]
  apply Finset.sum_lt_sum (fun k _ => h.2 k)
  by_contra hall
  push_neg at hall
  apply hne
  apply eq_of_partialSums_eq h.1
  intro k hk
  exact le_antisymm (h.2 k) (hall k (Finset.mem_range.2 (by rw [← h.1]; omega)))

end YoungDiagram

namespace SymFun

variable {F : Type*} [Field F]

/-! ### Linearity -/

/-- The coefficient of `x^μ` in `N` variables of `f - g` is the difference of the coefficients of
`f` and `g`. -/
theorem monCoeff_sub (N : ℕ) (μ : YoungDiagram) (f g : SymFun F) :
    monCoeff N μ (f - g) = monCoeff N μ f - monCoeff N μ g := by
  simp [monCoeff, map_sub]

/-- The coefficient of `x^μ` in `N` variables of `f + g` is the sum of the coefficients of `f`
and `g`. -/
theorem monCoeff_add (N : ℕ) (μ : YoungDiagram) (f g : SymFun F) :
    monCoeff N μ (f + g) = monCoeff N μ f + monCoeff N μ g := by
  simp [monCoeff, map_add]

/-- The coefficient of `x^μ` in `N` variables of `c f` is `c` times that of `f`. -/
theorem monCoeff_smul (N : ℕ) (μ : YoungDiagram) (c : F) (f : SymFun F) :
    monCoeff N μ (c • f) = c * monCoeff N μ f := by
  simp [monCoeff, map_smul]

/-- The coefficient of `x^μ` in `N` variables of a finite sum is the sum of the coefficients. -/
theorem monCoeff_sum {ι : Type*} (N : ℕ) (μ : YoungDiagram) (s : Finset ι)
    (f : ι → SymFun F) : monCoeff N μ (∑ i ∈ s, f i) = ∑ i ∈ s, monCoeff N μ (f i) := by
  simp [monCoeff, map_sum, coeff_sum]

/-- For a finite set `s` of power-sum types containing the support of `f`,
`diagForm w f g = Σ_{ρ ∈ s} [p_ρ]f · [p_ρ]g · w(ρ)`. -/
theorem diagForm_eq_sum_of_subset (w : PowType → F) {f g : SymFun F} {s : Finset PowType}
    (hs : f.support ⊆ s) : diagForm w f g = ∑ ρ ∈ s, coeff ρ f * coeff ρ g * w ρ := by
  unfold diagForm
  apply Finset.sum_subset hs
  intro ρ _ hρ
  rw [notMem_support_iff.1 hρ]
  ring

/-- The diagonal form is symmetric: `diagForm w f g = diagForm w g f`. -/
theorem diagForm_comm (w : PowType → F) (f g : SymFun F) : diagForm w f g = diagForm w g f := by
  rw [diagForm_eq_sum_of_subset w (s := f.support ∪ g.support) Finset.subset_union_left,
    diagForm_eq_sum_of_subset w (s := f.support ∪ g.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun ρ _ => by ring

/-- The diagonal form is additive in its second argument. -/
theorem diagForm_add_right (w : PowType → F) (f g h : SymFun F) :
    diagForm w f (g + h) = diagForm w f g + diagForm w f h := by
  unfold diagForm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by rw [coeff_add]; ring

/-- `diagForm w f (c g) = c · diagForm w f g`. -/
theorem diagForm_smul_right (w : PowType → F) (f g : SymFun F) (c : F) :
    diagForm w f (c • g) = c * diagForm w f g := by
  unfold diagForm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by rw [coeff_smul, smul_eq_mul]; ring

/-- `diagForm w f 0 = 0`. -/
theorem diagForm_zero_right (w : PowType → F) (f : SymFun F) : diagForm w f 0 = 0 := by
  simp [diagForm]

/-- `diagForm w (f - g) h = diagForm w f h - diagForm w g h`. -/
theorem diagForm_sub_left (w : PowType → F) (f g h : SymFun F) :
    diagForm w (f - g) h = diagForm w f h - diagForm w g h := by
  rw [diagForm_comm w (f - g), diagForm_comm w f, diagForm_comm w g]
  unfold diagForm
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by rw [coeff_sub]; ring

/-- If `D` is orthogonal to every element of `S`, it is orthogonal to the span of `S`. -/
theorem diagForm_eq_zero_of_mem_span (w : PowType → F) {D : SymFun F} {S : Set (SymFun F)}
    (hS : ∀ x ∈ S, diagForm w D x = 0) {x : SymFun F} (hx : x ∈ Submodule.span F S) :
    diagForm w D x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact diagForm_zero_right w D
  | add y z _ _ hy hz => rw [diagForm_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [diagForm_smul_right, hy, mul_zero]

/-! ### Triangular elimination -/

variable [CharZero F]

/-- Let `P` satisfy the triangularity and monicity of `IsOrthoTriangular`. A homogeneous `f` of
degree `|λ|` whose nonzero `m_μ`-coefficients all have `μ < λ` and `domMeasure μ < k` is a
combination of the `P_μ` with `μ < λ`. -/
theorem mem_span_of_monCoeff {form : SymFun F → SymFun F → F} {P : YoungDiagram → SymFun F}
    (hP : IsOrthoTriangular form P) (lam : YoungDiagram) :
    ∀ k : ℕ, ∀ f : SymFun F, IsHomogeneous f lam.size →
      (∀ μ : YoungDiagram, μ.length ≤ lam.size → monCoeff lam.size μ f ≠ 0 →
        μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < k) →
      f ∈ Submodule.span F (P '' {μ | μ.DomLE lam ∧ μ ≠ lam}) := by
  intro k
  induction k with
  | zero =>
    intro f hf hsupp
    have hf0 : f = 0 := eq_zero_of_monCoeff hf fun μ hμ => by
      by_contra hne
      exact Nat.not_lt_zero _ (hsupp μ hμ hne).2.2
    rw [hf0]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro f hf hsupp
    set n := lam.size with hn
    have hfin := (finite_monSupport n f).subset
      (t := {μ | μ.length ≤ n ∧ monCoeff n μ f ≠ 0 ∧ μ.domMeasure = k})
      (fun μ hμ => ⟨hμ.1, hμ.2.1⟩)
    set A := hfin.toFinset with hAdef
    have hA : ∀ ν, ν ∈ A ↔ ν.length ≤ n ∧ monCoeff n ν f ≠ 0 ∧ ν.domMeasure = k :=
      fun ν => Set.Finite.mem_toFinset hfin
    have hAlam : ∀ ν ∈ A, ν.DomLE lam ∧ ν ≠ lam := fun ν hν => by
      obtain ⟨h1, h2, _⟩ := (hA ν).1 hν
      exact ⟨(hsupp ν h1 h2).1, (hsupp ν h1 h2).2.1⟩
    have hsizeA : ∀ ν ∈ A, ν.size = n := fun ν hν => (hAlam ν hν).1.1
    have hsum_mem : ∑ ν ∈ A, monCoeff n ν f • P ν ∈
        Submodule.span F (P '' {μ | μ.DomLE lam ∧ μ ≠ lam}) :=
      Submodule.sum_mem _ fun ν hν =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, hAlam ν hν, rfl⟩)
    set f' := f - ∑ ν ∈ A, monCoeff n ν f • P ν with hf'def
    have hf' : IsHomogeneous f' n := by
      refine (weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) n).sub_mem hf
        (Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_)
      have h := hP.homogeneous ν
      rw [hsizeA ν hν] at h
      exact h
    have hcoeff : ∀ μ, monCoeff n μ f' =
        monCoeff n μ f - ∑ ν ∈ A, monCoeff n ν f * monCoeff n μ (P ν) := by
      intro μ
      rw [hf'def, monCoeff_sub, monCoeff_sum]
      simp only [monCoeff_smul]
    have htri : ∀ ν ∈ A, ∀ μ : YoungDiagram, μ.length ≤ n → monCoeff n μ (P ν) ≠ 0 →
        μ.DomLE ν := by
      intro ν hν μ hμ hPν
      have hsν := hsizeA ν hν
      exact hP.triangular ν μ (by rw [hsν]; exact hμ) (by rw [hsν]; exact hPν)
    have hsupp' : ∀ μ : YoungDiagram, μ.length ≤ n → monCoeff n μ f' ≠ 0 →
        μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < k := by
      intro μ hμ hne
      rw [hcoeff] at hne
      by_cases hμA : μ ∈ A
      · exfalso
        apply hne
        obtain ⟨_, _, hkμ⟩ := (hA μ).1 hμA
        rw [Finset.sum_eq_single μ]
        · have hmon : monCoeff n μ (P μ) = 1 := by
            rw [← hsizeA μ hμA]
            exact hP.monic μ
          rw [hmon, mul_one, sub_self]
        · intro ν hν hνμ
          by_contra hprod
          have hdom := htri ν hν μ hμ (right_ne_zero_of_mul hprod)
          have hlt := YoungDiagram.domMeasure_lt hdom (Ne.symm hνμ)
          rw [hkμ, ((hA ν).1 hν).2.2] at hlt
          exact lt_irrefl _ hlt
        · intro h
          exact absurd hμA h
      · by_cases hfμ : monCoeff n μ f ≠ 0
        · obtain ⟨h1, h2, h3⟩ := hsupp μ hμ hfμ
          refine ⟨h1, h2, ?_⟩
          have : μ.domMeasure ≠ k := fun hk => hμA ((hA μ).2 ⟨hμ, hfμ, hk⟩)
          omega
        · push_neg at hfμ
          rw [hfμ, zero_sub, neg_ne_zero] at hne
          obtain ⟨ν, hν, hνne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hdom := htri ν hν μ hμ (right_ne_zero_of_mul hνne)
          have hμν : μ ≠ ν := fun h => hμA (h ▸ hν)
          have hlt := YoungDiagram.domMeasure_lt hdom hμν
          have hkν := ((hA ν).1 hν).2.2
          obtain ⟨hνlam, hνne'⟩ := hAlam ν hν
          have h1 := YoungDiagram.domMeasure_lt hνlam hνne'
          refine ⟨hdom.trans hνlam, ?_, by omega⟩
          intro hμlam
          rw [hμlam] at hlt
          omega
    have hmem := ih f' hf' hsupp'
    have hf_eq : f = f' + ∑ ν ∈ A, monCoeff n ν f • P ν := by
      rw [hf'def, sub_add_cancel]
    rw [hf_eq]
    exact Submodule.add_mem _ hmem hsum_mem

/-- **Uniqueness in Macdonald VI (4.7).** If the diagonal form `diagForm w` is anisotropic,
at most one family satisfies `IsOrthoTriangular (diagForm w)`. -/
theorem IsOrthoTriangular.unique {w : PowType → F}
    (hw : ∀ f : SymFun F, diagForm w f f = 0 → f = 0) {P P' : YoungDiagram → SymFun F}
    (hP : IsOrthoTriangular (diagForm w) P) (hP' : IsOrthoTriangular (diagForm w) P') :
    P = P' := by
  funext lam
  generalize hm : lam.domMeasure = m
  induction m using Nat.strong_induction_on generalizing lam with
  | _ m ih =>
    set n := lam.size with hn
    set D := P lam - P' lam with hD
    have hDhom : IsHomogeneous D n :=
      (weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) n).sub_mem
        (hP.homogeneous lam) (hP'.homogeneous lam)
    have hDsupp : ∀ μ : YoungDiagram, μ.length ≤ n → monCoeff n μ D ≠ 0 →
        μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < lam.domMeasure := by
      intro μ hμ hne
      rw [hD, monCoeff_sub] at hne
      by_cases hμl : μ = lam
      · exfalso
        apply hne
        rw [hμl, hP.monic, hP'.monic, sub_self]
      · have hor : monCoeff n μ (P lam) ≠ 0 ∨ monCoeff n μ (P' lam) ≠ 0 := by
          by_contra h
          push_neg at h
          rw [h.1, h.2, sub_self] at hne
          exact hne rfl
        have hdom : μ.DomLE lam := by
          rcases hor with h | h
          · exact hP.triangular lam μ hμ h
          · exact hP'.triangular lam μ hμ h
        exact ⟨hdom, hμl, YoungDiagram.domMeasure_lt hdom hμl⟩
    have hspan := mem_span_of_monCoeff hP lam lam.domMeasure D hDhom hDsupp
    have horth : ∀ x ∈ P '' {μ | μ.DomLE lam ∧ μ ≠ lam}, diagForm w D x = 0 := by
      rintro _ ⟨μ, ⟨hdom, hne⟩, rfl⟩
      have hPμ : P μ = P' μ :=
        ih μ.domMeasure (by rw [← hm]; exact YoungDiagram.domMeasure_lt hdom hne) μ rfl
      rw [hD, diagForm_sub_left, hP.orthogonal lam μ (Ne.symm hne), hPμ,
        hP'.orthogonal lam μ (Ne.symm hne), sub_zero]
    have hDD : diagForm w D D = 0 := diagForm_eq_zero_of_mem_span w horth hspan
    exact sub_eq_zero.1 (hw D hDD)

end SymFun
