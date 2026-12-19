import StanleyConj.Hook21FlowEquivariant

/-!
# The equivariant hook coefficient from Mickler's lattice kernel

Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, 5 September 2026, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `def:trichartkernel`,
`lem:trichartindep`, `def:master`, `def:gfrak`, `eq:UnvsUall` and
`eq:stanleydef`. We prove the formal specialization at the component
ratios and deduce the corresponding identity for the GSG character.
The hook occurs first as in `Hook21FlowPairing`. The reference product
and active factor are the manuscript's. We retain the endpoint of the
general component formula.
-/

noncomputable section
open Finset Geo SymFun UnionCorr Hook21
namespace MacdonaldFlow.Hook
open Component

variable {k : ℕ} {ι : Type} [Fintype ι] {ν lam : YoungDiagram}

/-- Signed integral chart coordinates can be used even if some entries
are negative, provided the margins are in the cone. This includes the
spanning-tree formula of `def:trichartkernel` and proves chart independence. -/
theorem kernel_eq_chart (a : Fin (growingColumns ν lam) → ι → ℤ)
    (T : Box (growingColumns ν lam) → ℤ) (ht : InCone (boundary T)) :
    includeLaurent (Component.kernel (Xnode ν lam) (Znode ν lam) a (boundary T)) =
      ∏ e, boxZeta (Xnode ν lam) (Znode ν lam) a e ^ T e := by
  have aux {v : Ratios ι} (hv : v ≠ 0) (g : Fin (growingColumns ν lam) → ℤ)
      (hg : 0 ≤ ∑ i, g i) :
      v ^ (∑ i, g i).toNat = ∏ i, v ^ g i := by
    rw [← zpow_natCast,Int.toNat_of_nonneg hg]
    generalize (univ : Finset (Fin (growingColumns ν lam))) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,zpow_add₀ hv,ih]
  rw [kernel_eq_twisted,← node_eq_boxZeta]
  simp only [Hook.kernel,boundary,node,mul_zpow,prod_mul_distrib,Fintype.prod_prod_type]
  congr 1
  · exact prod_congr rfl fun i _ => aux
      (single_ne _ (div_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)))
      (fun j => T (i,j)) (ht.1 i)
  · rw [prod_comm (f := fun i j => source (Xnode ν lam) a j ^ T (i,j))]
    exact prod_congr rfl fun j _ => aux
      (single_ne _ (div_ne_zero (pow_ne_zero _ macT_ne_zero) (pow_ne_zero _ macQ_ne_zero)))
      (fun i => T (i,j)) (ht.2.1 j)

/-- For every supported hook triple with nonempty second input there
is one grading giving the cleared face formula on every triangulation.
The identity includes horizontal overlaps, with no rational box denominators. -/
theorem exists_equivariant_faces (hn : 0 < ν.size)
    (hs : SchurSupported (hook21 k) ν lam) :
    ∃ (A : TangentCoordinates (hook21 k) ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      D.physical = plane ∧ SliceTransport D ratios ∧
      ∀ F : Triangulation (growingColumns ν lam),
        includeLaurent (character D D.physical ratios) =
          endpoint (hook21 k) ν lam (labels ν lam) *
            ∑ G ∈ F.faces, clearedFace
              (scalar (Gap ν lam) ∘ hookCoefficient k (growingColumns ν lam))
              (boxZeta (Xnode ν lam) (Znode ν lam) (labels ν lam)) G := by
  have hk : 0 < (hook21 k).size := by rw [hook21_size_eq]; omega
  obtain ⟨A,D,hd,ht,h⟩ := Component.exists_component_polytope_sum hk hn hs
  obtain ⟨P,hP⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  refine ⟨A,D,hd,ht,fun F => ?_⟩
  rw [h P hP,numerator_eq_faces hP k (growing_pos hs.size) _ F]

/-- Mickler's active hook formula at the component box characters.
For an L-shaped triple one grading gives this formula for every triangulation.
The mixed unit converts the all-upper product to the manuscript's reference
product. The endpoint is the GSG normalization of the general theorem. -/
theorem exists_equivariant_mixed_active (hL : Zeta.LShaped ν lam k) :
    ∃ (A : TangentCoordinates (hook21 k) ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      D.physical = plane ∧ SliceTransport D ratios ∧
      ∀ F : Triangulation (growingColumns ν lam),
        let M := boxZeta (Xnode ν lam) (Znode ν lam) (labels ν lam)
        mixedUnit M * includeLaurent (character D D.physical ratios) =
          endpoint (hook21 k) ν lam (labels ν lam) *
            (scalar (Gap ν lam) (hookScalar k * beta^(growingColumns ν lam-1)) *
              activeFactor k F M) := by
  have hv : lam ∈ vStrips ν (k+2) :=
    (SchurFacts.mem_vStrips_iff _ _ _).mpr ⟨hL.2.1,hL.1⟩
  have hc := one_lt_lrCoeff_hook21_iff.mpr hL
  have hs : SchurSupported (hook21 k) ν lam := by
    rw [SchurSupported,lrCoeff_eq_hallForm,mul_comm,← lrCoeff_eq_hallForm]
    exact lt_trans zero_lt_one hc
  have hn : 0 < ν.size := by
    by_contra! h
    have he : ν = ⊥ := YoungDiagram.ext (card_eq_zero.mp (Nat.eq_zero_of_le_zero h))
    rw [he,SchurFacts.lrCoeff_bot_left] at hc
    split at hc <;> norm_num at hc
  have hk : 0 < (hook21 k).size := by rw [hook21_size_eq]; omega
  obtain ⟨A,D,hd,ht,h⟩ := Component.exists_component_polytope_sum hk hn hs
  obtain ⟨P,hP⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  refine ⟨A,D,hd,ht,fun F => ?_⟩
  dsimp only
  rw [h P hP,mul_left_comm,numerator_eq_mixed_active hP hv _ F]

end MacdonaldFlow.Hook
