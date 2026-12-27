import StanleyConj.GenConeCoords
import StanleyConj.GenKPolyLinear
import StanleyConj.UnionTangentCoordsChange
import StanleyConj.HookRibbonCotangentY
import StanleyConj.HookRibbonGrading
import StanleyConj.UnionMacEquivariant

/-!
# Cancelling free coordinates in the graded hook model

For two positive residual ranks, the matrix torus separates the coordinates
of `Y_{a,b}`. A graded isomorphism after adjoining polynomial variables on
each side therefore suffices to construct a grading on the original cone.
The argument extends the change of basis used for the staircase core in
`Hook21CoreGrading`. We allow the characters of all the linear equations
to be specified independently, even at coincident physical weights.

The geometric input is an isomorphism of graded quotient rings with a
balance of ambient weights. An identity of K-polynomials alone would
give no change of coordinates on the original space.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

/-- If a multiset of prescribed characters restricts to a list of physical
weights, the characters can be assigned to the indices of that list with
the prescribed multiplicities. No injectivity of restriction is required. -/
theorem lift_weight_list {ι α β : Type} [Zero α] (π : α → β) (l : ι → β)
    (s : Finset ι) (M : Multiset α) (h : s.val.map l = M.map π) :
    ∃ w : ι → α, s.val.map w = M ∧ ∀ i ∈ s, π (w i) = l i := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    have hc := congrArg Multiset.card h
    simp at hc
    exact ⟨fun _ => 0, by simpa using (Multiset.card_eq_zero.mp hc.symm).symm, by simp⟩
  | insert i s hi ih =>
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons] at h
    obtain ⟨x, hx, hxi⟩ := Multiset.mem_map.mp
      (show l i ∈ M.map π by rw [← h]; simp)
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, hxi] at h
    obtain ⟨w, hw, hp⟩ := ih M' (by simpa using h)
    refine ⟨Function.update w i x, ?_, ?_⟩
    · rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, Function.update_self]
      congr 1
      refine Eq.trans (Multiset.map_congr rfl fun j hj => ?_) hw
      exact Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ Finset.mem_val.mp hj)) _ _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using hxi
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hp j hj


variable {a b : ℕ}

/-- An entry weight determines its row and column by their two basis
coefficients. -/
theorem tt_indices {p : ℕ} {i j k l : Fin p} (h : tt i j = tt k l) :
    i = k ∧ j = l := by
  have hr := congrArg (fun z : Wt p => z (.row i)) h
  have hc := congrArg (fun z : Wt p => z (.col j)) h
  simp [tt, row, col, Finsupp.single_apply] at hr hc
  exact ⟨hr.symm, hc.symm⟩

/-- The four coordinate types have respective beta coefficients
`0, 1, -b, b+1`. For positive ranks the torus separates all coordinates,
so a nonzero component of a free direction can be considered separately. -/
theorem wY_injective (a : ℕ) (hb : 0 < b) : Function.Injective (wY a b) := by
  intro y z h
  have he := congrArg (fun x : Wt (a+b+1) => x .beta) h
  cases y <;> cases z <;>
    simp [wY, tt, row, col, bet] at he <;>
    try omega
  · obtain ⟨rfl, rfl⟩ := tt_indices h
    rfl
  · simp only [wY, sub_right_inj] at h
    obtain ⟨rfl, rfl⟩ := tt_indices h
    rfl
  all_goals rfl

/-- The scheme tangent cone of the matrix model has no linear equations
when both residual ranks are positive. -/
theorem no_linear_form_Y (ha : 0 < a) (hb : 0 < b)
    (g : MvPolynomial (YCoord (a+b+1)) ℂ) (hg : g ∈ tangentConeIdeal (Yideal a b))
    (hd : g.IsHomogeneous 1) : g = 0 := by
  rw [LinCone.eq_sum_of_isHomogeneous_one hd]
  simp [tangentCone_Y_no_linear ha hb g hg]


variable {μ ν lam : YoungDiagram} {S F Y H L : Type}
  [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]

/-- A separating grading on a cone without linear equations lets us cancel
the extra affine factors of a graded isomorphism. The resulting tangent
coordinates have the prescribed refined grading on the residual cone and
one Euler factor per linear equation. Only the physical multiset of those
equations is fixed by the ambient weight balance. -/
theorem grading_of_stabilized_cone (A : TangentCoordinates μ ν lam)
    (wS : S → TBasis →₀ ℤ) (wF : F → TBasis →₀ ℤ) (v : Y → TBasis →₀ ℤ)
    (J : Ideal (MvPolynomial Y ℂ)) (y₀ : Y)
    (P : GrMaps (Sum.elim A.weight wS) (Sum.elim v wF)
      (A.coneIdeal.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hs : ∀ i, wS i .deg = 1) (hf : ∀ i, wF i .deg = 1) (hv : ∀ i, v i .deg = 1)
    (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0)
    (wT : Y → H →₀ ℤ) (hinj : Function.Injective wT) (hJT : IsHomogeneousIdeal wT J)
    (π : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) (sec : (TBasis →₀ ℤ) → (L →₀ ℤ))
    (hsec : Function.RightInverse sec π)
    (w : Y → L →₀ ℤ) (hw : ∀ i, π (w i) = v i) (hJR : IsHomogeneousIdeal w J)
    (M : Multiset (L →₀ ℤ))
    (hbal : Finset.univ.val.map A.weight + Finset.univ.val.map wS =
      Finset.univ.val.map v + Finset.univ.val.map wF + M.map π) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B L), D.physical = π ∧
      kPoly D.weight B.coneIdeal = altSumM M (kPoly w J) := by
  classical
  have hL : ∀ x, Sum.elim A.weight wS x TBasis.deg = 1 := by
    rintro (i | i)
    · exact A.degree i
    · exact hs i
  have hR : ∀ x, Sum.elim v wF x TBasis.deg = 1 := by
    rintro (i | i)
    · exact hv i
    · exact hf i
  -- A coordinate touched by a free direction differentiates the ideal into itself.
  set p : Y → Prop := fun y => ∀ s, ConeCoords.freeCoeff P s (Sum.inl y) = 0
  have hJ0 : J = (J.comap (rename (Subtype.val : {y // p y} → Y))).map
      (rename Subtype.val) := by
    refine ConeCoords.pderivSplitting Y p J fun y hy g hg => ?_
    simp only [p, not_forall] at hy
    obtain ⟨s, h⟩ := hy
    exact ConeCoords.pderiv_mem_of_freeCoeff_ne P hL hR hJ wT hinj hJT s y h hg
  set J₀ := J.comap (rename (Subtype.val : {y // p y} → Y))
  obtain ⟨N, l, W, b, hbw, hideal, hbalL⟩ :=
    ConeCoords.exists_split_coords P hL hR A.homogeneous y₀ hJ hJ0
  have hl : Finset.univ.val.map l = M.map π := add_left_cancel (hbalL.symm.trans hbal)
  obtain ⟨n, hn, hπ⟩ := lift_weight_list π l Finset.univ M hl
  have hldeg : ∀ k, l k TBasis.deg = 1 := by
    intro k
    obtain ⟨j, hj⟩ : ∃ j, b (.inr k) j ≠ 0 := by
      by_contra! he
      exact b.ne_zero _ (funext he)
    have e : A.weight j = l k := by
      by_contra h
      exact hj (hbw (.inr k) j h)
    rw [← e, A.degree]
  let w' : ({y // p y} ⊕ W) ⊕ Fin N → TBasis →₀ ℤ :=
    Sum.elim (Sum.elim (fun y => v y.1) fun z => A.weight z.1) l
  have hdeg : ∀ k, w' k TBasis.deg = 1 := by
    rintro ((y | z) | k)
    · exact hv y.1
    · exact A.degree z.1
    · exact hldeg k
  set θ := WtCoords.basisAlgEquiv b
  let B := A.changeCoords w' hdeg θ (WtCoords.basisAlgEquiv_symm_hom b hbw)
  have hcone : B.coneIdeal = (J₀.map (rename Sum.inl)).map (rename Sum.inl) ⊔
      Ideal.span (Set.range fun k : Fin N => X (Sum.inr k)) :=
    (A.changeCoords_coneIdeal w' hdeg θ _).trans hideal
  -- Keep the refined weights on the residual variables. Free coordinates
  -- can be assigned any lift of their physical weights.
  have hJ₀ : IsHomogeneousIdeal (fun y : {y // p y} => w y.1) J₀ :=
    KPolyFinite.isHomogeneousIdeal_comap_rename (Subtype.val : {y // p y} → Y) w J hJR
  let wr : {y // p y} ⊕ W → L →₀ ℤ :=
    Sum.elim (fun y => w y.1) fun z => sec (A.weight z.1)
  have hQ : IsHomogeneousIdeal wr (J₀.map (rename Sum.inl)) :=
    isHomogeneousIdeal_map_rename_inl _ _ _ hJ₀
  let D : ConeGrading B L :=
    { weight := Sum.elim wr n
      homogeneous := by
        rw [hcone]
        exact isHomogeneousIdeal_map_inl_sup_span _ _ _ hQ
      physical := π
      restrict_weight := by
        rintro ((y | z) | k)
        · exact hw y.1
        · exact hsec (A.weight z.1)
        · exact hπ k (Finset.mem_univ k) }
  refine ⟨B, D, rfl, ?_⟩
  obtain ⟨χ, hχ⟩ := D.positive
  have hpos : IsPositiveGrading w := by
    refine ⟨(Finsupp.applyAddHom TBasis.deg).comp π, fun y => ?_⟩
    change 0 < π (w y) .deg
    rw [hw, hv]
    exact zero_lt_one
  show kPoly (Sum.elim wr n) B.coneIdeal = _
  rw [hcone, kPoly_map_inl_sup_span, hn]
  unfold wr
  rw [kPoly_map_rename_inl _ _ ⟨χ, fun x => hχ (Sum.inl x)⟩ _ hJ₀]
  conv_rhs => rw [hJ0]
  rw [kPoly_map_rename_subtype p _ hpos J₀ hJ₀]

end SymFun.HookRibbon.Characters
