import StanleyConj.DolegaComparisonSplit

/-!
# The ideals of allocations and components at a prime

The ideal of a tensor product in (3) of `notes/macdonald_cumulants/schur_positivity.md` is the sum
of the ideals of its factors, each written in the variables of its own labels. This file proves
this, and it computes the images of the ideal of an allocation and of the ideal of a component under
a ring map as sums of the evaluated equations of `StanleyConj.DolegaComparisonBase`.
-/

open MvPolynomial PiTensorProduct UnionCorr.Isospectral Dolega.Refinement
open scoped Classical TensorProduct

namespace Dolega.Moving.Comparison
noncomputable section

set_option maxSynthPendingDepth 6

section Tensor

variable {S B L : Type} [CommRing S] [Finite B] {b : L → B} (F : Blocks S b)

/-- Write a polynomial in the labels of one block as a polynomial in all labels. -/
def inclusion (S : Type) [CommRing S] (b : L → B) (i : B) :
    Plane S {l // b l = i} →ₐ[S] Plane S L := rename fun w => (w.1.val, w.2)

set_option maxHeartbeats 500000 in
/-- The ideal of the tensor product is the sum of the ideals of its factors, each written in the
variables of its own block. -/
theorem tensor_eq : tensorIdeal F = ⨆ i, (F i).map (inclusion S b i).toRingHom := by
  let := Fintype.ofFinite B
  let J := ⨆ i, (F i).map (inclusion S b i).toRingHom
  apply le_antisymm
  · let A := fun i => Plane S {l // b l = i} ⧸ F i
    let g : ∀ i, A i →ₐ[S] Plane S L ⧸ J := fun i =>
      Ideal.Quotient.liftₐ (F i) ((Ideal.Quotient.mkₐ S J).comp (inclusion S b i)) (by
        intro x hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          ((le_iSup (fun k => (F k).map (inclusion S b k).toRingHom) i)
            (Ideal.mem_map_of_mem _ hx)))
    let m := (MultilinearMap.mkPiAlgebra S B (Plane S L ⧸ J)).compLinearMap
      (fun i => (g i).toLinearMap)
    let t : Tensor F →ₐ[S] Plane S L ⧸ J := liftAlgHom m
      (by simp [m]) (by intro x y; simp [m, Finset.prod_mul_distrib])
    have hs (i : B) (x : A i) : t (singleAlgHom (R := S) (A := A) i x) = g i x := by
      change PiTensorProduct.lift m (tprod S (Pi.mulSingle i x)) = _
      rw [PiTensorProduct.lift.tprod]
      change (∏ j, g j (Pi.mulSingle i x j)) = _
      rw [Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro j _ hj
        rw [Pi.mulSingle_eq_of_ne hj, map_one]
      · simp
    have he : t.comp (aeval (coordinate F)) = Ideal.Quotient.mkₐ S J := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [AlgHom.comp_apply, aeval_X, coordinate, hs]
      change Ideal.Quotient.mk J (rename _ (X _)) = _
      rw [rename_X]
      rfl
    intro x hx
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    change Ideal.Quotient.mkₐ S J x = 0
    rw [← he, AlgHom.comp_apply, show aeval (R := S) (coordinate F) x = 0 from hx, map_zero]
  · refine iSup_le fun i => Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    change aeval (R := S) (coordinate F) (rename (fun w => (w.1.val, w.2)) x) = 0
    rw [coordinate_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

omit [Finite B] in
/-- The ideal of the component g is obtained from the ideal of the tensor product by the inverse
permutation of the labels. -/
theorem component_eq (g : Equiv.Perm L) :
    component S (coordinate F) g =
      (tensorIdeal F).map (rename (fun w => (g.symm w.1, w.2))).toRingHom := by
  let e := (renameEquiv S (g.prodCongr (Equiv.refl (Fin 2)))).toRingEquiv
  change _ = (tensorIdeal F).map e.symm
  rw [Ideal.map_symm]
  ext p
  change value S (coordinate F) g p = 0 ↔
    aeval (R := S) (coordinate F) (rename (fun w => (g w.1, w.2)) p) = 0
  rw [aeval_rename]
  rfl

end Tensor

section Rows

variable {S L R ι B : Type} [CommRing S] [Algebra ℂ S] [Finite L] [CommRing R]
variable [Algebra ℂ R] [IsDomain R]
variable (lam : ι → YoungDiagram) (u : ι → S) (φ : S →ₐ[ℂ] R)

/-- A ring map sends the ideal of the ordered cover of one chart to the evaluated ideal at the
images of the coordinates. This includes the convention for no labels. -/
theorem chart_map (A : Finset ι) (hs : Nat.card L = (Rows.rowSum lam A).size)
    (f : Plane S L →+* R) (hf : ∀ x, f (C x) = φ x) :
    (Chart.ideal (S := S) (L := L) ⟨Rows.rowSum lam A, Rows.chartMap lam A u, hs⟩).map f =
      equations lam A (φ ∘ u) (fun l k => f (X (l,k))) := by
  let := Fintype.ofFinite L
  cases isEmpty_or_nonempty L with
  | inl h =>
    rw [Chart.ideal, ite_eq_right (not_nonempty_iff.mpr h), Ideal.map_bot,
      empty_equations lam _ _ _ (hs.symm.trans (by simp))]
  | inr h =>
    have he : (eval (fun w : L × Fin 2 => f (X w))).comp (MvPolynomial.map φ.toRingHom) = f := by
      apply MvPolynomial.ringHom_ext
      · intro x
        rw [RingHom.comp_apply, MvPolynomial.map_C, eval_C, hf]
        rfl
      · intro x
        rw [RingHom.comp_apply, MvPolynomial.map_X, eval_X]
    rw [Chart.ideal, ite_eq_left h, equations_def, ← Rows.comp_chartMap,
      ← map_orderedSpectrumFibreIdeal, Ideal.map_map, he]

/-- A ring map sends the ideal of the tensor product to the sum of the evaluated ideals of the
blocks. -/
theorem map_tensor [Finite B] (b : L → B) (A : B → Finset ι)
    (hs : ∀ i, Nat.card {l // b l = i} = (Rows.rowSum lam (A i)).size)
    (f : Plane S L →+* R) (hf : ∀ x, f (C x) = φ x) :
    (tensorIdeal (b := b) (chartBlocks (fun i =>
      ⟨Rows.rowSum lam (A i), Rows.chartMap lam (A i) u, hs i⟩))).map f =
      ⨆ i, equations lam (A i) (φ ∘ u) (fun l : {l // b l = i} => fun k => f (X (l.val,k))) := by
  rw [tensor_eq, Ideal.map_iSup]
  refine iSup_congr fun i => ?_
  have hc : ∀ x, (f.comp (inclusion S b i).toRingHom) (C x) = φ x := by
    intro x
    change f (rename _ (C x)) = φ x
    rw [rename_C, hf]
  rw [Ideal.map_map, chartBlocks, chart_map lam u φ (A i) (hs i) _ hc]
  have hx (l : {l // b l = i}) (k : Fin 2) :
      f (inclusion S b i (X (l,k))) = f (X (l.val,k)) := congrArg f (rename_X _ _)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hx]

end Rows

section Moving

variable {d : ℕ} (lam : Fin (d+1) → YoungDiagram)
variable {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R]
variable (φ : Base d →ₐ[ℂ] R) (f : Plane (Base d) (Label lam) →+* R)
variable (hf : ∀ x, f (C x) = φ x)

include hf in
/-- The image of the ideal of an allocation is the sum of the evaluated ideals of its blocks. -/
theorem map_allocation (π : Setoid (Fin (d+1))) (a : Allocation (input lam) π) :
    (chartIdeals (families lam π) a).map f =
      blocks lam (fun l k => f (X (l,k))) π a.val (φ ∘ Rows.shift d) :=
  map_tensor lam (Rows.shift d) φ a.val (members π) (allocation_size lam π a) f hf

include hf in
/-- The image of the ideal of the component g is the sum of the evaluated ideals of the inputs, with
the labels assigned by g. -/
theorem map_component (g : Equiv.Perm (Label lam)) :
    (component (Base d) (coordinate (chartBlocks (reference lam))) g).map f =
      ⨆ i, single lam (fun l k => f (X (l,k))) (input lam ∘ g) (φ ∘ Rows.shift d) i := by
  let b := input lam
  let j := fun w : Label lam × Fin 2 => (g.symm w.1, w.2)
  let r := f.comp (rename j).toRingHom
  have hr (x) : r (C x) = φ x := by
    change f (rename j (C x)) = _
    rw [rename_C, hf]
  have hs (i) : Nat.card {l // b l = i} = (Rows.rowSum lam {i}).size := by
    rw [Rows.size_rowSum, Finset.sum_singleton]
    exact input_size lam i
  rw [component_eq, Ideal.map_map]
  refine (map_tensor lam (Rows.shift d) φ b (fun i => {i}) hs r hr).trans ?_
  refine iSup_congr fun i => ?_
  let e : {l // (input lam ∘ g) l = i} ≃ {l // b l = i} :=
    Equiv.subtypeEquiv g (fun l => Iff.rfl)
  rw [← reindex lam _ _ _ e, single]
  congr 1
  funext l k
  change f (rename j (X (g l.val, k))) = f (X (l.val,k))
  rw [rename_X]
  simp only [j, Equiv.symm_apply_apply]

end Moving

end
end Dolega.Moving.Comparison
