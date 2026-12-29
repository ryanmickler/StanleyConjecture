import StanleyConj.DolegaEndpointsTensor

/-!
# Tensor products of ordered covers under a change of the base

The ideal of a tensor product of ordered covers in (3) of
`notes/macdonald_cumulants/schur_positivity.md` is the sum of the ideals of its factors. This file
concludes that its formation commutes with every change of the base ring. No flatness is needed.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Refinement MvPolynomial PiTensorProduct
open scoped TensorProduct

variable {S U L B : Type} [CommRing S] [CommRing U] [Fintype B] {b : L → B}

/-- A coordinate of a label in block i as a coordinate of a label. -/
def forgetLabel (b : L → B) (i : B) (v : {l // b l = i} × Fin 2) : L × Fin 2 :=
  (v.1.val, v.2)

/-- The ideal of the tensor product is the sum of the ideals of its factors, each written in the
variables of its own block. -/
theorem tensorIdeal_eq (F : Blocks S b) :
    tensorIdeal F = ⨆ i, (F i).map (rename (forgetLabel b i)) := by
  let J : Ideal (Plane S L) := ⨆ i, (F i).map (rename (forgetLabel b i))
  let Q := Plane S L ⧸ J
  let q := Ideal.Quotient.mk J
  let A := fun i => Plane S {l // b l = i} ⧸ F i
  let j (i) := singleAlgHom (R := S) (A := A) i
  let g (i) : A i →+* Q := Ideal.Quotient.lift (F i)
    (q.comp (rename (forgetLabel b i)).toRingHom) (by
      intro p hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (le_iSup (fun i => (F i).map (rename (forgetLabel b i))) i)
        (Ideal.mem_map_of_mem _ hp))
  have hg (i) (p : Plane S {l // b l = i}) :
      g i (Ideal.Quotient.mk _ p) = q (rename (forgetLabel b i) p) := rfl
  obtain ⟨f, hf, hj⟩ := tensor_map (S := S) (T := Q) A (q.comp C) g (by
    intro i r
    change g i (Ideal.Quotient.mk _ (C r)) = q (C r)
    rw [hg, rename_C])
  let e := aeval (R := S) (coordinate F)
  have eq : f.comp e.toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (aeval (R := S) (coordinate F) (C r)) = _
      rw [aeval_C]
      exact hf r
    · rintro ⟨l, d⟩
      change f (aeval (R := S) (coordinate F) (X (l,d))) = _
      rw [aeval_X]
      let v : {k // b k = b l} × Fin 2 := (⟨l, rfl⟩, d)
      change f (j (b l) (Ideal.Quotient.mk _ (X v))) = _
      have h (i) (x : A i) : f (j i x) = g i x := hj i x
      rw [h, hg, rename_X]
      rfl
  apply le_antisymm
  · intro p hp
    have he : e p = 0 := hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← eq]
    exact (congrArg f he).trans (map_zero f)
  · refine iSup_le fun i => Ideal.map_le_iff_le_comap.mpr ?_
    intro p hp
    change aeval (R := S) (coordinate F) (rename (fun v => (v.1.val, v.2)) p) = 0
    rw [coordinate_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

/-- The ideal of the tensor product commutes with every change of the base ring. -/
theorem map_tensorIdeal (F : Blocks S b) (s : S →+* U) :
    (tensorIdeal F).map (MvPolynomial.map s) =
      tensorIdeal (b := b) (fun i => (F i).map (MvPolynomial.map s)) := by
  rw [tensorIdeal_eq, tensorIdeal_eq, Ideal.map_iSup]
  refine iSup_congr fun i => ?_
  change ((F i).map (rename (forgetLabel b i)).toRingHom).map (MvPolynomial.map s) =
    ((F i).map (MvPolynomial.map s)).map (rename (forgetLabel b i)).toRingHom
  rw [Ideal.map_map, Ideal.map_map]
  apply congrArg (fun f : Plane S {l // b l = i} →+* Plane U L => (F i).map f)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro v
    simp

end
end Dolega.Endpoints
