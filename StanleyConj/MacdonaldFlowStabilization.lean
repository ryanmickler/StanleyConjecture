import StanleyConj.MacdonaldFlowResolution

/-!
# Adding a contractible pair to a graded free resolution

For the flow resolution conjecture we need to keep track of individual basis
labels, including on nonminimal resolutions. A new generator in degree d
and a copy of the same refined weight in degree d+1 form a two-term complex
with identity differential. This file implements the direct sum, including
the polynomial maps inducing the differentials on every weight space.
-/

noncomputable section

open MvPolynomial Geo Finset

namespace MacdonaldFlow.FreeTerms

variable {σ : Type} {w : σ → Weight} {I : Ideal (MvPolynomial σ ℂ)}

namespace Pair

/-- Original basis, then the lower and upper copies in degrees d and d+1. -/
abbrev Index (F : FreeTerms) (d i : ℕ) :=
  Fin (F.rank i) ⊕ PLift (d = i) ⊕ PLift (d+1 = i)

/-- Assign the same refined shift to both new generators. -/
def shift (F : FreeTerms) (d : ℕ) (a : Weight) (i : ℕ) : Index F d i → Weight :=
  Sum.elim (F.shift i) (fun _ => a)

/-- The enlarged free modules in the numerical indexing of `FreeTerms`. -/
abbrev terms (F : FreeTerms) (d : ℕ) (a : Weight) : FreeTerms where
  bound := max F.bound (d + 2)
  rank i := Fintype.card (Index F d i)
  bounded i hi := by
    obtain ⟨h, h'⟩ := max_le_iff.mp hi
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro (j | e | e)
    · exact (Nat.not_lt_zero j.val) (lt_of_lt_of_eq j.isLt (F.bounded i h))
    · have he : d = i := e.down
      omega
    · have he : d + 1 = i := e.down
      omega
  shift i := shift F d a i ∘ (Fintype.equivFin (Index F d i)).symm

variable (F : FreeTerms) (d : ℕ) (a : Weight)

/-- The three components of a vector before reindexing the basis. -/
abbrev Block (X Y : Type) (d i : ℕ) :=
  X × (PLift (d = i) → Y) × (PLift (d+1 = i) → Y)

/-- The identification with the direct sum in each refined weight. -/
def join (w : σ → Weight) (i : ℕ) (γ : Weight) :
    Block (F.piece w i γ) (gradedPiece w (γ-a)) d i ≃ₗ[ℂ] (terms F d a).piece w i γ := by
  let c : Index F d i → Weight := shift F d a i
  let P := fun j : Index F d i => ↥(gradedPiece w (γ - c j))
  let e : Block (F.piece w i γ) (gradedPiece w (γ-a)) d i ≃ₗ[ℂ] (∀ j, P j) :=
    { toFun := fun x j => match j with
        | .inl k => x.1 k
        | .inr (.inl h) => x.2.1 h
        | .inr (.inr h) => x.2.2 h
      invFun := fun y => (fun k => y (.inl k), fun h => y (.inr (.inl h)), fun h => y (.inr (.inr h)))
      left_inv := fun _ => rfl
      right_inv := fun y => by funext j; rcases j with _ | _ | _ <;> rfl
      map_add' := fun x y => by funext j; rcases j with _ | _ | _ <;> rfl
      map_smul' := fun r x => by funext j; rcases j with _ | _ | _ <;> rfl }
  exact e.trans (LinearEquiv.piCongrLeft' ℂ P (Fintype.equivFin _))

/-- Reindex polynomial vectors by the same permutation as the graded pieces. -/
def raw (S : Type) [CommRing S] (i : ℕ) :
    Block (Fin (F.rank i) → S) S d i ≃ₗ[S] (Fin (Fintype.card (Index F d i)) → S) := by
  let e : Block (Fin (F.rank i) → S) S d i ≃ₗ[S] (Index F d i → S) :=
    { toFun := fun x => Sum.elim x.1 (Sum.elim x.2.1 x.2.2)
      invFun := fun y => (fun k => y (.inl k), fun h => y (.inr (.inl h)), fun h => y (.inr (.inr h)))
      left_inv := fun _ => rfl
      right_inv := fun y => by funext j; rcases j with _ | _ | _ <;> rfl
      map_add' := fun x y => by funext j; rcases j with _ | _ | _ <;> rfl
      map_smul' := fun r x => by funext j; rcases j with _ | _ | _ <;> rfl }
  exact e.trans (LinearEquiv.piCongrLeft' S (fun _ => S) (Fintype.equivFin _))

/-- Forgetting the grading commutes with the direct sum identification. -/
theorem coordinates_join (w : σ → Weight) (i : ℕ) (γ : Weight)
    (x : Block (F.piece w i γ) (gradedPiece w (γ-a)) d i) :
    coordinates w (join F d a w i γ x) = raw F d (MvPolynomial σ ℂ) i
      (coordinates w x.1, fun h => (x.2.1 h).val, fun h => (x.2.2 h).val) := by
  funext k
  let y : ∀ j : Index F d i, ↥(gradedPiece w (γ - shift F d a i j)) := fun j =>
    match j with
    | .inl l => x.1 l
    | .inr (.inl h) => x.2.1 h
    | .inr (.inr h) => x.2.2 h
  change (y ((Fintype.equivFin (Index F d i)).symm k)).val =
    Sum.elim (coordinates w x.1) (Sum.elim (fun h => (x.2.1 h).val)
      (fun h => (x.2.2 h).val)) ((Fintype.equivFin (Index F d i)).symm k)
  rcases (Fintype.equivFin (Index F d i)).symm k with _ | _ | _ <;> rfl

section Maps

variable {S X X' Y : Type} [CommRing S] [AddCommGroup X] [Module S X]
  [AddCommGroup X'] [Module S X'] [AddCommGroup Y] [Module S Y]

/-- The differential acts as the old one on the original summand and takes
the upper copy identically to the lower one. -/
def step (d i : ℕ) (f : X' →ₗ[S] X) :
    Block X' Y d (i+1) →ₗ[S] Block X Y d i where
  toFun x := (f x.1, fun h => x.2.2 ⟨congrArg Nat.succ h.down⟩, 0)
  map_add' x y := by simp; rfl
  map_smul' r x := by simp; rfl

/-- In the image of a differential, the lower copy is arbitrary and
the upper copy is zero. -/
theorem mem_step (d i : ℕ) (f : X' →ₗ[S] X) (x : Block X Y d i) :
    x ∈ LinearMap.range (step d i f) ↔ x.1 ∈ LinearMap.range f ∧ x.2.2 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, hz⟩
    refine ⟨(y, 0, fun h => x.2.1 ⟨Nat.succ.inj h.down⟩), ?_⟩
    exact Prod.ext hy (Prod.ext rfl hz.symm)

/-- In the kernel of a differential, the lower copy is free and the upper
copy vanishes, in addition to the original kernel condition. -/
theorem step_eq_zero (d i : ℕ) (f : X' →ₗ[S] X) (x : Block X' Y d (i+1)) :
    step d i f x = 0 ↔ f x.1 = 0 ∧ x.2.2 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, funext fun k => congrFun
      (congrArg (fun z => z.2.1) h) ⟨Nat.succ.inj k.down⟩⟩
  · rintro ⟨h, h'⟩
    exact Prod.ext h (Prod.ext (funext fun k => congrFun h' ⟨congrArg Nat.succ k.down⟩) rfl)

end Maps

variable {F} (D : Resolution w I F)

/-- The block differential transported to the enlarged free terms. -/
def diff (i : ℕ) (γ : Weight) :
    (terms F d a).piece w (i+1) γ →ₗ[ℂ] (terms F d a).piece w i γ :=
  (join F d a w i γ).toLinearMap ∘ₗ step d i (D.d i γ) ∘ₗ
    (join F d a w (i+1) γ).symm.toLinearMap

/-- In block coordinates the new differential has one identity block. -/
theorem diff_join (i : ℕ) (γ : Weight)
    (x : Block (F.piece w (i+1) γ) (gradedPiece w (γ-a)) d (i+1)) :
    diff d a D i γ (join F d a w (i+1) γ x) = join F d a w i γ (step d i (D.d i γ) x) := by
  simp [diff]

/-- The image of the transported differential in block coordinates. -/
theorem mem_diff (i : ℕ) (γ : Weight)
    (x : Block (F.piece w i γ) (gradedPiece w (γ-a)) d i) :
    join F d a w i γ x ∈ LinearMap.range (diff d a D i γ) ↔
      x.1 ∈ LinearMap.range (D.d i γ) ∧ x.2.2 = 0 := by
  rw [← mem_step]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (join F d a w (i+1) γ).surjective y
    rw [diff_join] at hy
    exact ⟨z, (join F d a w i γ).injective hy⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, diff_join d a D i γ z⟩

/-- Direct sum with the shifted two-term identity complex. The augmentation
is zero on the new summand, including when the lower copy lies in degree zero. -/
def resolution : Resolution w I (terms F d a) where
  aug γ := D.aug γ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ (join F d a w 0 γ).symm.toLinearMap
  d := diff d a D
  onto γ y := by
    obtain ⟨x, rfl⟩ := D.onto γ y
    exact ⟨join F d a w 0 γ (x, 0), by simp⟩
  exact_zero γ := by
    ext y
    obtain ⟨x, rfl⟩ := (join F d a w 0 γ).surjective y
    have hz : x.2.2 = 0 := funext fun h => False.elim (Nat.succ_ne_zero d h.down)
    rw [mem_diff, D.exact_zero]
    simp [hz]
  exact_succ i γ := by
    ext y
    obtain ⟨x, rfl⟩ := (join F d a w (i+1) γ).surjective y
    rw [mem_diff, D.exact_succ, LinearMap.mem_ker, LinearMap.mem_ker, diff_join,
      LinearEquiv.map_eq_zero_iff, step_eq_zero]
  aug_linear := by
    obtain ⟨f, hf⟩ := D.aug_linear
    refine ⟨f ∘ₗ LinearMap.fst _ _ _ ∘ₗ (raw F d (MvPolynomial σ ℂ) 0).symm.toLinearMap, ?_⟩
    intro γ y p
    obtain ⟨x, rfl⟩ := (join F d a w 0 γ).surjective y
    rw [coordinates_join]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hf γ x.1 p
  d_linear i := by
    obtain ⟨f, hf⟩ := D.d_linear i
    refine ⟨(raw F d (MvPolynomial σ ℂ) i).toLinearMap ∘ₗ step d i f ∘ₗ
      (raw F d (MvPolynomial σ ℂ) (i+1)).symm.toLinearMap, ?_⟩
    intro γ y
    obtain ⟨x, rfl⟩ := (join F d a w (i+1) γ).surjective y
    rw [diff_join, coordinates_join, coordinates_join]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply congrArg (raw F d (MvPolynomial σ ℂ) i)
    exact Prod.ext (hf γ x.1) rfl

end Pair

variable {B : Type} [DecidableEq B] {F : FreeTerms}

/-- The multiset over a label records degrees and refined shifts, with no
alternating signs or cancellation. -/
def profile (L : F.Generator → B) (b : B) : Multiset (ℕ × Weight) :=
  (F.generators.filter fun g => L g = b).val.map fun g => (g.1, F.shift g.1 g.2)

/-- Counting labelled generators term by term, allowing trailing zero ranks. -/
theorem profile_eq_sum (L : F.Generator → B) (b : B) {N : ℕ} (h : F.bound ≤ N) :
    profile L b = ∑ i ∈ range N, ∑ j : Fin (F.rank i),
      if L ⟨i,j⟩ = b then ({(i, F.shift i j)} : Multiset (ℕ × Weight)) else 0 := by
  have H : profile L b = ∑ g ∈ F.generators,
      if L g = b then ({(g.1, F.shift g.1 g.2)} : Multiset (ℕ × Weight)) else 0 := by
    rw [← sum_filter, sum_eq_multiset_sum]
    exact (Multiset.sum_map_singleton (profile L b)).symm.trans (by
      rw [profile, Multiset.map_map]; rfl)
  rw [H, generators, sum_sigma]
  refine sum_subset (range_mono h) ?_
  intro i _ hi
  have : IsEmpty (Fin (F.rank i)) := by
    rw [F.bounded _ (le_of_not_gt (mt mem_range.mpr hi))]
    infer_instance
  rw [Fintype.sum_empty]

/-- Place the lower generator at b and the upper copy at the distinguished
label c. The old generators keep their labels. -/
def Pair.label (L : F.Generator → B) (b c : B) (d : ℕ) (a : Weight) :
    (Pair.terms F d a).Generator → B := fun g =>
  Sum.elim (fun j => L ⟨g.1,j⟩) (Sum.elim (fun _ => b) (fun _ => c))
    ((Fintype.equivFin (Pair.Index F d g.1)).symm g.2)

/-- Away from the distinguished label there is only the contribution of
the lower generator. This is an equality of multisets, before taking Euler
characters. -/
theorem Pair.profile_label (L : F.Generator → B) (b c : B) (d : ℕ) (a : Weight)
    {z : B} (hz : z ≠ c) :
    profile (Pair.label L b c d a) z = profile L z +
      if b = z then ({(d,a)} : Multiset (ℕ × Weight)) else 0 := by
  let N := max F.bound (d+2)
  have hd : d ∈ range N := mem_range.mpr (by dsimp [N]; omega)
  rw [profile_eq_sum _ _ (le_refl (Pair.terms F d a).bound),
    profile_eq_sum L z (show F.bound ≤ N from le_max_left _ _)]
  let p := if b = z then ({(d,a)} : Multiset (ℕ × Weight)) else 0
  have hp : p = ∑ i ∈ range N, if d = i then p else 0 := by simp [hd]
  conv_rhs => rhs; rw [show (if b = z then ({(d,a)} : Multiset (ℕ × Weight)) else 0) = _ from hp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Fintype.equivFin (Pair.Index F d i))]
  simp only [Pair.label, Pair.terms, Function.comp_apply, Equiv.symm_apply_apply,
    Pair.Index, Fintype.sum_sum_type, Pair.shift, Sum.elim_inl, Sum.elim_inr,
    Ne.symm hz, ↓reduceIte, sum_const_zero, add_zero]
  by_cases h : d = i
  · subst i
    have : Unique (PLift (d = d)) := ⟨⟨⟨rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp [p]
    rfl
  · have : IsEmpty (PLift (d = i)) := ⟨fun e => h e.down⟩
    simp [h]
    rfl

/-- Add a prescribed list at b, with all compensating copies placed at c. -/
private theorem add_profile (D : Resolution w I F) (L : F.Generator → B) (b c : B)
    (M : Multiset (ℕ × Weight)) :
    ∃ (G : FreeTerms) (L' : G.Generator → B), Nonempty (Resolution w I G) ∧
      ∀ z, z ≠ c → profile L' z = profile L z + if b = z then M else 0 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨F, L, ⟨D⟩, fun _ _ => by simp⟩
  | cons p M ih =>
    obtain ⟨G, L', ⟨D'⟩, h⟩ := ih
    refine ⟨_, Pair.label L' b c p.1 p.2, ⟨Pair.resolution _ _ D'⟩, ?_⟩
    intro z hz
    rw [Pair.profile_label _ _ _ _ _ hz, h z hz, add_assoc]
    by_cases he : b = z
    · simp only [he, ↓reduceIte, Prod.mk.eta, add_comm M, Multiset.singleton_add]
    · simp [he]

/-- Starting with any finite graded free resolution, prescribe the generator
multisets over every label except c. All old generators and the upper copy
of every contractible pair are assigned to c. -/
theorem prescribe_profiles [Fintype B] (D : Resolution w I F)
    (c : B) (M : B → Multiset (ℕ × Weight)) :
    ∃ (G : FreeTerms) (L : G.Generator → B), Nonempty (Resolution w I G) ∧
      ∀ z, z ≠ c → profile L z = M z := by
  suffices aux : ∀ s : Finset B, ∃ (G : FreeTerms) (L : G.Generator → B),
      Nonempty (Resolution w I G) ∧
      ∀ z, z ≠ c → profile L z = if z ∈ s then M z else 0 by
    simpa using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨F, fun _ => c, ⟨D⟩, fun z hz => ?_⟩
    simp [profile, Ne.symm hz]
  | @insert b s hb ih =>
    obtain ⟨G, L, ⟨D'⟩, h⟩ := ih
    obtain ⟨H, L', e, h'⟩ := add_profile D' L b c (M b)
    refine ⟨H, L', e, fun z hz => ?_⟩
    rw [h' z hz, h z hz]
    by_cases he : b = z
    · subst z
      simp [hb]
    · simp [he, Ne.symm he]

end MacdonaldFlow.FreeTerms
