import StanleyConj.HookRibbonInitialWindowSystem

/-!
# Simultaneous weak ranks and the vanishing ideal

Codex, `bdd_circular_facets.md` §§2 and 4 at 52e4bc7 (unpublished).
Size-one corner tests impose the triangular zeros. The Nullstellensatz
suffices for the passage to relations on the weak locus, since powers
preserve the support containment.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p : ℕ} {S : Finset (LSite p)} {x : NCoord p → ℂ}

/-- On the zero locus of the integral system every nonzero minor
has a chain witness of the same size. -/
theorem windowIdeal_chain (hx : x ∈ zeroLocus ℂ (windowIdeal S ℂ))
    (t corner : Bool) (l u k : ℕ) (h : rectMinor true x t corner l u k) :
    rectChain S t corner l u k := by
  obtain ⟨s,r,hs,hr,hm,hn⟩ := h
  by_contra he
  have hg : ((sqVariables ℤ p t).submatrix r s).det ∈ Ideal.span (forbiddenMinors S) :=
    Ideal.subset_span ⟨t,corner,l,u,k,s,r,hs,hr,hm,he,rfl⟩
  have hv := mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem (MvPolynomial.map (Int.castRingHom ℂ)) hg)
  rw [map_sqMinor,AlgHom.map_det] at hv
  apply hn
  refine Eq.trans (congrArg Matrix.det ?_) hv
  ext i j
  exact (aeval_X x (sqCell t (r i) (s j))).symm

/-- A nonzero coordinate at a common zero has the required
triangular orientation by the size-one test. -/
theorem windowIdeal_line (hx : x ∈ zeroLocus ℂ (windowIdeal S ℂ))
    (t : Bool) (i j : Fin p) (hn : x (sqCell t i j) ≠ 0) : j.val + t.toNat ≤ i.val := by
  have hm : rectMinor true x t true j.val i.val 1 := by
    refine ⟨fun _ => j,fun _ => i,fun a b h => (h.ne (Subsingleton.elim a b)).elim,
      fun a b h => (h.ne (Subsingleton.elim a b)).elim,
      fun _ => ⟨le_rfl,le_rfl⟩,?_⟩
    rw [det_fin_one]
    exact hn
  obtain ⟨C,_,ht,hc,h⟩ := windowIdeal_chain hx _ _ _ _ _ hm
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨hs,hr⟩ := h e he
  change e.tgt.val ≤ i.val at hr
  have hh : e.src.val + e.col.toNat ≤ e.tgt.val := e.property
  rw [ht.1 e he] at hh
  omega

/-- No extra off-line equations are needed for the weak rank locus. -/
theorem windowIdeal_zeroLocus (S : Finset (LSite p)) :
    zeroLocus ℂ (windowIdeal S ℂ) ⊆ lineUpper true S := by
  intro x hx
  refine ⟨?_,windowIdeal_chain hx⟩
  intro c h
  by_contra hn
  apply h
  cases c with
  | A i j => exact lineEntry_on true false j i (windowIdeal_line hx false i j hn)
  | B i j => exact lineEntry_on true true j i (windowIdeal_line hx true i j hn)

/-- Every polynomial relation on the weak locus has leading support
outside S, for the graded full-square order adapted to S. -/
theorem lineUpper_avoids (S : Finset (LSite p)) :
    let T := S.image (lineCoord true)
    AvoidsPlane (sqOrder T) T (vanishingIdeal ℂ (lineUpper true S)) := by
  intro T f hf hn hs
  have h : f ∈ (windowIdeal S ℂ).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact mem_vanishingIdeal_iff.mpr fun v hv =>
      mem_vanishingIdeal_iff.mp hf _ (windowIdeal_zeroLocus S hv)
  obtain ⟨n,hpow⟩ := Ideal.mem_radical_iff.mp h
  apply windowIdeal_avoids S _ hpow (pow_ne_zero n hn)
  rw [MonomialOrder.degree_pow]
  exact Finsupp.support_smul.trans hs

/-- Uniform scalar dilation preserves the simultaneous weak ranks. -/
theorem lineUpper_dilate (hx : x ∈ lineUpper true S) (z : ℂ) :
    (fun c => z ^ (1 : ℕ) * x c) ∈ lineUpper true S := by
  simp only [pow_one]
  refine ⟨fun c hc => by simp [hx.1 c hc],?_⟩
  rintro t corner l u k ⟨s,r,hs,hr,hm,hn⟩
  apply hx.2 t corner l u k
  refine ⟨s,r,hs,hr,hm,fun h => hn ?_⟩
  change (z • (localBlocks true x t).submatrix r s).det = 0
  rw [det_smul,h,mul_zero]

end SymFun.HookRibbon.Circular
