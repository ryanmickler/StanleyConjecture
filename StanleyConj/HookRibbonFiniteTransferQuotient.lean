import StanleyConj.HookRibbonFiniteTransferBasis

/-!
# Independent and spanning products in a filtered quotient

Codex, *Finite transfer for the circular initial ideal*, unpublished
`hook-transfer/progress.md` at `bbcaac4`, §3, “Two finite matrices”. The
quotient may be given by any linear map. Its kernel need not be homogeneous. The
two inclusions of leading monomials are used separately.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset MvPolynomial

variable {E K M ι : Type} [Field K] [AddCommGroup M] [Module K M]
  {d n : ℕ} {m : MonomialOrder.{0,0} E} (q : MvPolynomial E K →ₗ[K] M)

/-- A nonzero relation can be made monic without changing its leading
exponent or its image zero. -/
theorem normalize_relation {u : E →₀ ℕ}
    (h : ∃ f, q f = 0 ∧ f ≠ 0 ∧ m.degree f = u) :
    ∃ g, q g = 0 ∧ m.degree g = u ∧ coeff u g = 1 := by
  obtain ⟨f,hq,hf,rfl⟩ := h
  have hc := m.coeff_degree_ne_zero_iff.mpr hf
  refine ⟨(coeff (m.degree f) f)⁻¹ • f, by rw [map_smul,hq,smul_zero], ?_, ?_⟩
  · exact MonomialOrder.degree_smul_of_isRegular (IsRegular.of_ne_zero (inv_ne_zero hc))
  · rw [coeff_smul,smul_eq_mul,inv_mul_cancel₀ hc]

/-- If every nonzero relation in the cutoff has a monic relation in
the chosen subspace with the same leading exponent, all the relations
in the cutoff belong to that subspace. Subtraction strictly decreases
the leading exponent unless the remainder vanishes. -/
theorem relations_le_span (hm : DegreeFirst m) (W : Submodule K (MvPolynomial E K))
    (h : ∀ f, q f = 0 → f ≠ 0 → (m.degree f).degree ≤ n →
      ∃ g ∈ W, q g = 0 ∧ m.degree g = m.degree f ∧ coeff (m.degree f) g = 1)
    (p : MvPolynomial E K) (hp : p ∈ restrictTotalDegree E K n) (hq : q p = 0) :
    p ∈ W := by
  have aux : ∀ c : m.syn, ∀ f, m.toSyn (m.degree f) = c → q f = 0 →
      (m.degree f).degree ≤ n → f ∈ W := by
    intro c
    induction c using WellFoundedLT.induction with | ind c ih
    intro f he hqf hf
    by_cases hz : f = 0
    · rw [hz]
      exact W.zero_mem
    obtain ⟨g,hg,hqg,hd,hc⟩ := h f hqf hz hf
    let a := coeff (m.degree f) f
    have hr : f - a • g ∈ W := by
      by_cases hr : f - a • g = 0
      · rw [hr]
        exact W.zero_mem
      have lt : m.toSyn (m.degree (f - a • g)) < m.toSyn (m.degree f) := by
        refine lt_of_le_of_ne (m.degree_sub_le.trans (max_le le_rfl
          (m.degree_smul_le.trans_eq (congrArg m.toSyn hd)))) ?_
        intro heq
        apply m.coeff_degree_ne_zero_iff.mpr hr
        rw [m.toSyn.injective heq,coeff_sub,coeff_smul,hc,smul_eq_mul,mul_one,sub_self]
      exact ih _ (lt.trans_eq he) _ rfl (by rw [map_sub,hqf,map_smul,hqg,smul_zero,sub_zero])
        ((hm _ _ lt.le).trans hf)
    exact sub_add_cancel f (a • g) ▸ W.add_mem hr (W.smul_mem a hg)
  by_cases hz : p = 0
  · rw [hz]
    exact W.zero_mem
  exact aux _ p rfl hq (hp (m.degree_mem_support hz))

variable [Fintype E] [DecidableEq E] [Fintype ι] {Δ : Finset (Finset E)}
  {s : ι → E →₀ ℕ} {α : ι → Fin d →₀ ℕ}

/-- **Spanning direction.** If every nonface through the cutoff leads
a relation, the generic products span every polynomial of that degree
or less after applying the quotient map. -/
theorem SpecialBasis.spanning (h : SpecialBasis K Δ n s α) (hm : DegreeFirst m)
    (hd : ∀ i, (s i).degree + (α i).degree ≤ n)
    (hl : ∀ u : E →₀ ℕ, u.degree ≤ n → u.support ∉ Δ →
      ∃ f, q f = 0 ∧ f ≠ 0 ∧ m.degree f = u) :
    Generically (fun A : Matrix (Fin d) E K => ∀ f ∈ restrictTotalDegree E K n,
      q f ∈ Submodule.span K (Set.range (fun i => q (parameterProduct A (s i) (α i))))) := by
  have lift (j : Nonface Δ n) := normalize_relation q
    (hl j.val (nonface_spec j).1 (nonface_spec j).2)
  choose t hq ht using lift
  refine (h.transfer m t ht).imp ?_
  intro A hli f hf
  have hs := h.span hli (by
    rintro (i|j)
    · exact (mem_restrictTotalDegree _ _ _).mpr ((parameterProduct_degree _ _ _).trans (hd i))
    · intro u hu
      exact (hm.term_le (f := t j) hu).trans
        (show (m.degree (t j)).degree ≤ n by rw [(ht j).1]; exact (nonface_spec j).1))
  rw [← hs] at hf
  have hmem := Submodule.mem_map_of_mem (f := q) hf
  rw [Submodule.map_span] at hmem
  refine Submodule.span_le.mpr ?_ hmem
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  cases i with
  | inl i => exact Submodule.subset_span ⟨i,rfl⟩
  | inr j =>
    rw [Sum.elim_inr, hq j]
    exact Submodule.zero_mem _

/-- **Independence direction.** If no leading exponent of a relation
in the cutoff is on a face, the generic products are independent
after applying the quotient map. A nonface without a relation retains
its monomial column, so no converse inclusion is required. -/
theorem SpecialBasis.independent (h : SpecialBasis K Δ n s α) (hm : DegreeFirst m)
    (hd : ∀ i, (s i).degree + (α i).degree ≤ n)
    (hu : ∀ f, q f = 0 → f ≠ 0 → (m.degree f).degree ≤ n → (m.degree f).support ∉ Δ) :
    Generically (fun A : Matrix (Fin d) E K =>
      LinearIndependent K (fun i => q (parameterProduct A (s i) (α i)))) := by
  classical
  have lift (j : Nonface Δ n) : ∃ g : MvPolynomial E K,
      (m.degree g = j.val ∧ coeff j.val g = 1) ∧
      ((∃ f, q f = 0 ∧ f ≠ 0 ∧ m.degree f = j.val) → q g = 0) := by
    by_cases hj : ∃ f, q f = 0 ∧ f ≠ 0 ∧ m.degree f = j.val
    · obtain ⟨g,hg,ht⟩ := normalize_relation q hj
      exact ⟨g,ht,fun _ => hg⟩
    · exact ⟨monomial j.val 1, by simp [MonomialOrder.degree_monomial,coeff_monomial],
        fun h => (hj h).elim⟩
  choose t ht hq using lift
  have hspan (f : MvPolynomial E K) (hf : f ∈ restrictTotalDegree E K n) (hz : q f = 0) :
      f ∈ Submodule.span K (Set.range t) := by
    refine relations_le_span q (n := n) hm _ ?_ f hf hz
    intro p hp hp0 hp'
    let j : Nonface Δ n := ⟨m.degree p, mem_sdiff.mpr ⟨mem_degreeBall.mpr hp',
      fun h => hu p hp hp0 hp' (mem_filter.mp h).2⟩⟩
    exact ⟨t j,Submodule.subset_span ⟨j,rfl⟩,hq j ⟨p,hp,hp0,rfl⟩,ht j⟩
  refine (h.transfer m t ht).imp ?_
  intro A hli
  let v := fun i => parameterProduct A (s i) (α i)
  obtain ⟨hi,_,hdis⟩ := linearIndependent_sum.mp hli
  change LinearIndependent K v at hi
  change Disjoint (Submodule.span K (Set.range v)) (Submodule.span K (Set.range t)) at hdis
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  refine Submodule.disjoint_def.mp hdis _ ?_ (hspan _ ?_ ?_)
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact (mem_restrictTotalDegree _ _ _).mpr ((parameterProduct_degree _ _ _).trans (hd i))
  · rw [map_sum]
    simp only [map_smul]
    exact hc

end SymFun.HookRibbon.Circular.FiniteTransfer
