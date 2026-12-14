import StanleyConj.MacdonaldFlowResolution

/-!
# Adding contractible pairs to a graded free resolution

This module adds a direct summand 0 → A(−a) → A(−a) → 0, with identity
differential, in homological degrees d + 1 and d, to a finite graded free
resolution of ℂ[z_σ]/I, where A = ℂ[z_σ] and a is a weight. The result is again
a resolution of ℂ[z_σ]/I (`MacdonaldFlow.FreeTerms.Pair.resolution`). Repeating
this with labelled generators gives a resolution in which the generators with
any label other than one chosen label c form any prescribed finite multisets of
homological degrees and weights
(`MacdonaldFlow.FreeTerms.prescribe_profiles`). This is the step of the reduction
of the flow resolution conjecture (`MacdonaldFlow.Cone.FlowResolutionConjecture`,
an open statement) that realizes prescribed generator lists in a single exact
complex. The resolutions obtained are not minimal.

## Notation

* Free terms F, resolutions and weights are as in `MacdonaldFlowResolution`.
* For free terms F, a homological degree d and a weight a, the *enlarged free
  terms* (`MacdonaldFlow.FreeTerms.Pair.terms F d a`) are the free terms of F with
  one more generator of shift a in degree d and one more in degree d + 1.
* For a labelling L of the generators by a set B and b in B, the profile
  (`MacdonaldFlow.FreeTerms.profile L b`) is the multiset of pairs (homological
  degree, shift) of the generators with label b.

## Main results

* `MacdonaldFlow.FreeTerms.Pair.resolution`: the direct sum of a resolution with
  the identity complex A(−a) → A(−a) in degrees d + 1 and d is a resolution of
  the same quotient. The augmentation is zero on the new summand.
* `MacdonaldFlow.FreeTerms.Pair.profile_label`: if the new generator in degree d
  has label b and the new generator in degree d + 1 has label c, then the profile
  at every label z ≠ c increases by (d, a) if z = b and is otherwise unchanged.
* `MacdonaldFlow.FreeTerms.prescribe_profiles`: for every resolution, every
  finite set B, every c in B and every family M of finite multisets indexed by B,
  there are a resolution of the same quotient and a labelling of its generators
  whose profile at each z ≠ c is M(z).

## Sources

`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §3, "Realizing the
lists by a single exact complex", paragraph "Adding identity pairs".
-/

noncomputable section

open MvPolynomial Geo Finset

namespace MacdonaldFlow.FreeTerms

variable {σ : Type} {w : σ → Weight} {I : Ideal (MvPolynomial σ ℂ)}

namespace Pair

/-- The generators of the enlarged free term in degree i: the original generators,
the new generator if i = d, and the new generator if i = d + 1. -/
abbrev Index (F : FreeTerms) (d i : ℕ) :=
  Fin (F.rank i) ⊕ PLift (d = i) ⊕ PLift (d+1 = i)

/-- The shifts of the enlarged free term: the original shifts, and the weight a for
both new generators. -/
def shift (F : FreeTerms) (d : ℕ) (a : Weight) (i : ℕ) : Index F d i → Weight :=
  Sum.elim (F.shift i) (fun _ => a)

/-- The enlarged free terms: one more generator of shift a in degree d and one more
in degree d + 1, with the generators in each degree renumbered. The bound is the
larger of the old bound and d + 2. -/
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

/-- A vector of the enlarged free term in degree i, in three components: the
original component, the component of the new generator in degree d (present only
if i = d), and that of the new generator in degree d + 1 (present only if
i = d + 1). -/
abbrev Block (X Y : Type) (d i : ℕ) :=
  X × (PLift (d = i) → Y) × (PLift (d+1 = i) → Y)

/-- The linear isomorphism, in each weight γ, from the three-component vectors to
the weight γ part of the enlarged free term in degree i. -/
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

/-- The same isomorphism for tuples of elements of a commutative ring S, before
restricting to a weight. -/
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

/-- Taking underlying tuples of polynomials commutes with the two
isomorphisms `MacdonaldFlow.FreeTerms.Pair.join` and
`MacdonaldFlow.FreeTerms.Pair.raw`. -/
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

/-- The enlarged differential from degree i + 1 to degree i in three components:
the old differential f on the original component, the identity from the new
component in degree d + 1 to the new component in degree d, and zero
otherwise. -/
def step (d i : ℕ) (f : X' →ₗ[S] X) :
    Block X' Y d (i+1) →ₗ[S] Block X Y d i where
  toFun x := (f x.1, fun h => x.2.2 ⟨congrArg Nat.succ h.down⟩, 0)
  map_add' x y := by simp; rfl
  map_smul' r x := by simp; rfl

/-- A vector lies in the image of the enlarged differential if and only if its
original component lies in the image of f and its component in degree d + 1 is
zero. The component in degree d is arbitrary. -/
theorem mem_step (d i : ℕ) (f : X' →ₗ[S] X) (x : Block X Y d i) :
    x ∈ LinearMap.range (step d i f) ↔ x.1 ∈ LinearMap.range f ∧ x.2.2 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, hz⟩
    refine ⟨(y, 0, fun h => x.2.1 ⟨Nat.succ.inj h.down⟩), ?_⟩
    exact Prod.ext hy (Prod.ext rfl hz.symm)

/-- A vector lies in the kernel of the enlarged differential if and only if f
vanishes on its original component and its component in degree d + 1 is
zero. -/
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

/-- The differential of the enlarged resolution in weight γ: the enlarged
differential `MacdonaldFlow.FreeTerms.Pair.step` transported by the isomorphisms
`MacdonaldFlow.FreeTerms.Pair.join`. -/
def diff (i : ℕ) (γ : Weight) :
    (terms F d a).piece w (i+1) γ →ₗ[ℂ] (terms F d a).piece w i γ :=
  (join F d a w i γ).toLinearMap ∘ₗ step d i (D.d i γ) ∘ₗ
    (join F d a w (i+1) γ).symm.toLinearMap

/-- In three-component coordinates the new differential is
`MacdonaldFlow.FreeTerms.Pair.step` applied to the old differential. -/
theorem diff_join (i : ℕ) (γ : Weight)
    (x : Block (F.piece w (i+1) γ) (gradedPiece w (γ-a)) d (i+1)) :
    diff d a D i γ (join F d a w (i+1) γ x) = join F d a w i γ (step d i (D.d i γ) x) := by
  simp [diff]

/-- A vector lies in the image of the new differential if and only if its original
component lies in the image of the old differential and its component in degree
d + 1 is zero. -/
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

/-- The direct sum of a resolution of ℂ[z_σ]/I with the identity complex
A(−a) → A(−a) in degrees d + 1 and d is a resolution of ℂ[z_σ]/I. The
augmentation is zero on the new summand, also when d = 0. -/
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

/-- The profile of a label b: the multiset of pairs (homological degree, shift)
of the generators with label b. It has no signs, and nothing cancels. -/
def profile (L : F.Generator → B) (b : B) : Multiset (ℕ × Weight) :=
  (F.generators.filter fun g => L g = b).val.map fun g => (g.1, F.shift g.1 g.2)

/-- For every N at least the bound of F, the profile of b is the sum over degrees
i < N and generators j in degree i with label b of the singleton
{(i, shift of j)}. -/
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

/-- The labelling of the enlarged free terms: the old generators keep their labels
from L, the new generator in degree d has label b and the new generator in
degree d + 1 has label c. -/
def Pair.label (L : F.Generator → B) (b c : B) (d : ℕ) (a : Weight) :
    (Pair.terms F d a).Generator → B := fun g =>
  Sum.elim (fun j => L ⟨g.1,j⟩) (Sum.elim (fun _ => b) (fun _ => c))
    ((Fintype.equivFin (Pair.Index F d g.1)).symm g.2)

/-- For every label z ≠ c, the profile of z for the enlarged labelling is the
profile of z for L plus {(d, a)} if b = z. This is an equality of multisets, not
of alternating sums. -/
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

/-- For a resolution with a labelling L, labels b and c, and a finite multiset M
of pairs (degree, weight), there are a resolution of the same quotient and a
labelling whose profile at each z ≠ c is the profile for L plus M if z = b. In
the proof, the added generators in the degrees one higher have label c. -/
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

/-- Let D be a finite graded free resolution of ℂ[z_σ]/I, B a finite set of labels,
c in B and M a family of finite multisets of pairs (degree, weight) indexed by B.
Then there are free terms G, a resolution of ℂ[z_σ]/I with free terms G and a
labelling of the generators of G whose profile at every z ≠ c is M(z). The
statement says nothing about the generators with label c. In the proof, these
are all generators of D and the generators in the degrees one higher of the
added pairs. -/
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
