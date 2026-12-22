import StanleyConj.MacdonaldFlowJointBalance

/-!
# Assigning component characters to the equations of the union cone

In §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), a normal coordinate is zero on the cone, so its
extra character may be chosen independently. The two tests here are
physical equality and a bound on multiplicities of the coordinates not
in the ideal. Neither test requires finding a lift of the weights.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr UnionCorr.StairTC

namespace MacdonaldFlow.Component

open Classical

/-- A multiset of refined weights can be distributed over prescribed
slots whenever the restricted characters agree with multiplicities. -/
theorem assign_slots {σ α β : Type} (s : Finset σ) (p : α → β) (w : σ → α)
    (M : Multiset α) (h : M.map p = s.val.map (p ∘ w)) :
    ∃ f : σ → α, (∀ i ∉ s, f i = w i) ∧ (∀ i, p (f i) = p (w i)) ∧ s.val.map f = M := by
  induction s using Finset.cons_induction_on generalizing M with
  | empty =>
    simp only [empty_val, Multiset.map_zero, Multiset.map_eq_zero] at h
    exact ⟨w,fun _ _ => rfl,fun _ => rfl,by simp [h]⟩
  | @cons i s hi ih =>
    rw [cons_val, Multiset.map_cons] at h
    obtain ⟨x,hx,hp⟩ := Multiset.mem_map.mp (show p (w i) ∈ M.map p by
      rw [h]; exact Multiset.mem_cons_self _ _)
    obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, hp, Function.comp_apply, Multiset.cons_inj_right] at h
    obtain ⟨f,hf,he,hm⟩ := ih N h
    refine ⟨Function.update f i x,?_,?_,?_⟩
    · intro j hj
      simp only [mem_cons, not_or] at hj
      rw [Function.update_of_ne hj.1, hf _ hj.2]
    · intro j
      by_cases hji : j = i
      · subst j; simpa using hp
      · rw [Function.update_of_ne hji, he]
    · rw [cons_val, Multiset.map_cons, Function.update_self, ← hm]
      congr 1
      exact Multiset.map_congr rfl fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hi hj) _ _

/-- Keep the weights of active coordinates fixed. The remaining slots
receive the required labels by cancellation of the physical multisets. -/
theorem assign_normals {σ α β : Type} [Fintype σ] (p : α → β) (w : σ → α)
    (active : σ → Prop) [DecidablePred active] (F R : Multiset α)
    (bound : F + (univ.filter active).val.map w ≤ R)
    (physical : F.map p + univ.val.map (p ∘ w) = R.map p) :
    ∃ f : σ → α, (∀ i, active i → f i = w i) ∧ (∀ i, p (f i) = p (w i)) ∧
      F + univ.val.map f = R := by
  let s := univ.filter active
  let t := univ.filter fun i => ¬active i
  have st : (univ : Finset σ).val = s.val + t.val := (Multiset.filter_add_not active _).symm
  obtain ⟨M,hM⟩ := exists_add_of_le bound
  have e : M.map p = t.val.map (p ∘ w) := by
    rw [st, hM, Multiset.map_add, ← add_assoc, Multiset.map_add, Multiset.map_add,
      Multiset.map_map] at physical
    exact (add_left_cancel physical).symm
  obtain ⟨f,hf,hp,he⟩ := assign_slots t p w M e
  have ha (i) (hi : active i) : f i = w i :=
    hf _ fun hj => (mem_filter.mp hj).2 hi
  refine ⟨f,ha,hp,?_⟩
  have hx : s.val.map f = s.val.map w :=
    Multiset.map_congr rfl fun i hi => ha i (mem_filter.mp hi).2
  rw [st, Multiset.map_add, hx, he, ← add_assoc]
  exact hM.symm

namespace WindowSplit

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
    {D : ConeGrading A (TBasis ⊕ Gap ν lam)} (W : WindowSplit D)

/-- Fixed summands on the union side of the joint balance. -/
def fixed : Multiset ((TBasis ⊕ Gap ν lam) →₀ ℤ) :=
  let N := normals μ ν lam (labels ν lam)
  (N.missing + N.orbitDual).map joint +
    univ.val.map (fun t : W.T => windowWeight μ ν lam W.L t.val)

/-- Target multiset after restoring the smooth coordinates. -/
def target : Multiset ((TBasis ⊕ Gap ν lam) →₀ ℤ) :=
  let N := normals μ ν lam (labels ν lam)
  (N.nested + N.high).map joint +
    (tangentWts μ).map (trivialWeight (Gap ν lam) ∘ addDeg) +
    verticalJoint μ ν lam + directJoint ν lam (μ.colLen 1) +
    univ.val.map (trivialWeight (Gap ν lam) ∘ refineW .deg W.L)

/-- The plane restriction must agree before assigning component weights. -/
def PhysicalBalance : Prop :=
  W.fixed.map plane + univ.val.map A.weight = W.target.map plane

/-- For each joint weight, the target must accommodate the fixed weights
and the union generators that are nonzero in the quotient. -/
def GeneratorBound : Prop :=
  W.fixed + (univ.filter fun i => X i ∉ A.coneIdeal).val.map D.weight ≤ W.target

/-- Choose the normal characters by multiplicity, before any use of the window theorem. -/
theorem exists_jointBalance (hd : D.physical = plane)
    (hp : W.PhysicalBalance) (hb : W.GeneratorBound) :
    ∃ U : NormalLift D, (U.split W).JointBalance := by
  have he : plane ∘ D.weight = A.weight := by rw [← hd]; exact funext D.restrict_weight
  obtain ⟨f,hf,hp',hm⟩ := assign_normals plane D.weight (fun i => X i ∉ A.coneIdeal)
    W.fixed W.target hb (by rw [he]; exact hp)
  let U : NormalLift D := ⟨f,fun i => by rw [hd,hp']; exact congrFun he i,hf⟩
  have hj : (U.split W).JointBalance := by
    unfold JointBalance
    dsimp only
    rw [add_right_comm]
    exact hm
  exact ⟨U,hj⟩

/-- The two character tests suffice for an assignment on the vanishing
coordinates and hence for the original slice transport statement. -/
theorem exists_sliceTransport (hd : D.physical = plane) (hs : SchurSupported μ ν lam)
    (hp : W.PhysicalBalance) (hb : W.GeneratorBound) :
    ∃ U : NormalLift D, (U.split W).JointBalance ∧ SliceTransport U.grading ratios := by
  obtain ⟨U,hj⟩ := W.exists_jointBalance hd hp hb
  exact ⟨U,hj,(U.split W).sliceTransport_of_joint hd hs hj⟩

/-- The two tests are also necessary for joint balance by a lift on
these coordinates. The equivalence concerns this splitting and this
normal assignment problem. -/
theorem exists_jointBalance_iff (hd : D.physical = plane) :
    (∃ U : NormalLift D, (U.split W).JointBalance) ↔ W.PhysicalBalance ∧ W.GeneratorBound := by
  constructor
  · rintro ⟨U,h⟩
    unfold JointBalance at h
    dsimp only at h
    rw [add_right_comm] at h
    change W.fixed + univ.val.map U.weight = W.target at h
    constructor
    · have he : plane ∘ U.weight = A.weight := by rw [← hd]; exact funext U.physical
      unfold PhysicalBalance
      rw [← h, Multiset.map_add, Multiset.map_map, he]
    · unfold GeneratorBound
      rw [← h, Multiset.add_le_add_iff_left]
      let s := univ.filter fun i => X i ∉ A.coneIdeal
      have he : s.val.map D.weight = s.val.map U.weight :=
        Multiset.map_congr rfl fun i hi => (U.agree i (mem_filter.mp hi).2).symm
      rw [he]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
  · rintro ⟨hp,hb⟩
    exact W.exists_jointBalance hd hp hb

open SymFun UnionCorr.MonSymm in
/-- With the two finite character tests, choose the ambient normal lift
and compute its GSG coefficient by the component kernel. -/
theorem exists_component_polytope_sum (hd : D.physical = plane)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hn : 0 < ν.size) (hs : SchurSupported μ ν lam)
    (hp : W.PhysicalBalance) (hb : W.GeneratorBound) :
    ∃ U : NormalLift D, SliceTransport U.grading ratios ∧
      includeLaurent (character U.grading U.grading.physical ratios) =
        endpoint μ ν lam (labels ν lam) * includeLaurent (numerator P μ ν lam (labels ν lam)) := by
  obtain ⟨U,_,h⟩ := W.exists_sliceTransport hd hs hp hb
  exact ⟨U,h,component_polytope_sum _ _ hP hm hn hs h⟩

end WindowSplit

end MacdonaldFlow.Component
