import StanleyConj.DolegaComplex
import StanleyConj.DolegaExactTop
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Localization of the cochains

The terms of the complex (5) of `notes/macdonald_cumulants/schur_positivity.md` are finite products
of endpoint modules, indexed by the strict chains that start at the one-block partition. This file
deduces that they are finite and flat when the endpoint modules are, and that localizing the
cochains gives the cochains of the localized diagram, with the same differential. A contraction for
the localized diagram then gives one for the localized complex.
-/

namespace Dolega.Exact

open Dolega.Complex

noncomputable section

variable {R P : Type*} [CommRing R] [PartialOrder P] {n : ℕ} {b x z : P}

/-- A finite poset has finitely many weak chains of fixed length with
prescribed upper bound and endpoint. -/
theorem finite_weakChain [Finite P] (n : ℕ) (b z : P) :
    Finite (WeakChain P n b z) := by
  induction n generalizing b with
  | zero =>
    have : Subsingleton (WeakChain P 0 b z) := by
      constructor
      intro s t
      cases s
      cases t
      rfl
    infer_instance
  | succ n ih =>
    let f : (Σ x : Set.Iic b, WeakChain P n x.val z) → WeakChain P (n+1) b z :=
      fun s => .cons s.1.property s.2
    have : ∀ x : Set.Iic b, Finite (WeakChain P n x.val z) := fun x => ih x.val
    apply Finite.of_surjective f
    intro s
    cases s with
    | cons h t => exact ⟨⟨⟨_, h⟩, t⟩, rfl⟩

section Coordinates

variable [OrderTop P]

/-- The coordinates used by (5) are exactly the strict chains with first
vertex equal to the top, including the one-vertex chain in degree zero. -/
def active : {n : ℕ} → {z : P} → WeakChain P (n+1) ⊤ z → Prop
  | _, _, .cons (x := x) h s => x = ⊤ ∧ (WeakChain.cons h s).Strict

/-- Index for a cochain coordinate, recording its endpoint. -/
abbrev Coordinates (P : Type*) [PartialOrder P] [OrderTop P] (n : ℕ) :=
  Σ z, {s : WeakChain P (n+1) ⊤ z // active s}

/-- The relative coordinates in every degree form a finite type. -/
theorem finite_coordinates [Finite P] (n : ℕ) : Finite (Coordinates P n) := by
  have : ∀ z : P, Finite (WeakChain P (n+1) ⊤ z) := finite_weakChain (n+1) ⊤
  unfold Coordinates
  infer_instance

variable (A : Diagram R P)

/-- Extension by zero in the relative normalized complex vanishes on
all coordinates excluded from (5). -/
theorem cochain_eq_zero_off_active (c : Cochain A n) (s : WeakChain P (n+1) ⊤ z)
    (hs : ¬active s) : c.val z s = 0 := by
  cases s with
  | @cons _ _ x _ h t =>
    by_cases hx : x = ⊤
    · exact c.property.1 _ _ fun ht => hs ⟨hx, ht⟩
    · exact congrFun (congrFun (c.property.2 x h hx) z) t

/-- Restriction to the strict chains starting at the top identifies the
relative term with the product of its endpoint modules. -/
def cochainEquiv (n : ℕ) :
    Cochain A n ≃ₗ[R] ∀ s : Coordinates P n, A.obj s.1 := by
  classical
  let e : Cochain A n →ₗ[R] ∀ s : Coordinates P n, A.obj s.1 :=
    { toFun := fun c s => c.val s.1 s.2.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective e
  constructor
  · intro c c' he
    apply Subtype.ext
    funext z s
    by_cases hs : active s
    · exact congrFun he ⟨z, s, hs⟩
    · rw [cochain_eq_zero_off_active A c s hs, cochain_eq_zero_off_active A c' s hs]
  · intro v
    let c : Raw A ⊤ (n+1) := fun z s => if hs : active s then v ⟨z, s, hs⟩ else 0
    have hc : c ∈ Cochain A n := by
      constructor
      · intro z s hs
        refine dite_eq_right ?_
        cases s
        exact fun h => hs h.2
      · intro x h hx
        funext z s
        exact dite_eq_right fun hs => hx hs.1
    refine ⟨⟨c, hc⟩, ?_⟩
    funext s
    exact dite_eq_left s.2.property

/-- If the diagram is pointwise finite, every cochain term is finite. -/
theorem finite_cochain [Finite P] (hf : ∀ z, Module.Finite R (A.obj z)) (n : ℕ) :
    Module.Finite R (Cochain A n) := by
  let := finite_coordinates (P := P) n
  exact Module.Finite.equiv (cochainEquiv A n).symm

/-- If the diagram is pointwise flat, every cochain term is flat. -/
theorem flat_cochain [Finite P] (hf : ∀ z, Module.Flat R (A.obj z)) (n : ℕ) :
    Module.Flat R (Cochain A n) := by
  classical
  let := finite_coordinates (P := P) n
  let := Fintype.ofFinite (Coordinates P n)
  exact Module.Flat.of_linearEquiv ((cochainEquiv A n).trans
    (DirectSum.linearEquivFunOnFintype R (Coordinates P n) (fun s => A.obj s.1)).symm)

/-- If there are no strict chains of length `n+2` starting at the top,
the differential out of degree `n` is zero. -/
theorem d_eq_zero_of_no_chains (hn : IsEmpty (Coordinates P (n+1))) : d A n = 0 := by
  apply LinearMap.ext
  intro c
  apply (cochainEquiv A (n+1)).injective
  funext s
  exact isEmptyElim s

end Coordinates

section Localization

variable (A : Diagram R P) (S : Submonoid R)

/-- Localize every coefficient module and restriction map at `S`. -/
abbrev localizedDiagram : Diagram (Localization S) P where
  obj z := LocalizedModule S (A.obj z)
  res h := LocalizedModule.map S (A.res h)
  res_id c := by
    induction c using LocalizedModule.induction_on with
    | _ c s => rw [LocalizedModule.map_mk, A.res_id]
  res_comp h k c := by
    induction c using LocalizedModule.induction_on with
    | _ c s => rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        A.res_comp]

/-- Apply the localization map to every entry of a raw cochain. -/
def localRaw (b : P) (n : ℕ) :
    Raw A b n →ₗ[R] Raw (localizedDiagram A S) b n where
  toFun c z s := LocalizedModule.mkLinearMap S (A.obj z) (c z s)
  map_add' c c' := by
    funext z s
    exact map_add (LocalizedModule.mkLinearMap S (A.obj z)) _ _
  map_smul' r c := by
    funext z s
    exact map_smul (LocalizedModule.mkLinearMap S (A.obj z)) _ _

/-- Entrywise localization commutes with taking a first vertex. -/
theorem first_localRaw (h : x ≤ b) (c : Raw A b (n+1)) :
    first (localizedDiagram A S) h (localRaw A S _ _ c) =
      localRaw A S _ _ (first A h c) := rfl

/-- Entrywise localization commutes with restriction. For an empty list,
this is the formula for the localized coefficient map on a fraction. -/
theorem restrict_localRaw (h : x ≤ b) (c : Raw A b n) :
    restrict (localizedDiagram A S) h _ (localRaw A S _ _ c) =
      localRaw A S _ _ (restrict A h _ c) := by
  cases n with
  | zero =>
    funext z s
    cases s
    exact LocalizedModule.map_mk S (A.res h) (c b .nil) 1
  | succ n => exact first_ext _ fun _ _ => rfl

/-- The alternating face differential on raw cochains commutes with
localization, including its last face. -/
theorem delta_localRaw (c : Raw A b n) :
    delta (localizedDiagram A S) _ (localRaw A S _ _ c) =
      localRaw A S _ _ (delta A _ c) := by
  induction n generalizing b with
  | zero =>
    apply first_ext
    intro x h
    rw [first_localRaw, first_delta_zero, first_delta_zero, restrict_localRaw]
  | succ n ih =>
    apply first_ext
    intro x h
    rw [first_localRaw, first_delta, first_delta, restrict_localRaw, first_localRaw, ih, map_sub]

variable [OrderTop P]

/-- Entrywise localization respects the relative and normalization
conditions, so it maps the cochains to those of the localized diagram. -/
def localCochain (n : ℕ) :
    Cochain A n →ₗ[R] Cochain (localizedDiagram A S) n where
  toFun c := ⟨localRaw A S _ _ c.val, by
    constructor
    · intro z s hs
      change LocalizedModule.mkLinearMap S (A.obj z) (c.val z s) = 0
      rw [c.property.1 z s hs, map_zero]
    · intro x h hx
      rw [first_localRaw, c.property.2 _ _ hx, map_zero]⟩
  map_add' c c' := Subtype.ext (map_add (localRaw A S _ _) _ _)
  map_smul' r c := Subtype.ext (map_smul (localRaw A S _ _) _ _)

/-- The normalized differential (6) commutes with localization. -/
theorem d_localCochain (c : Cochain A n) :
    d (localizedDiagram A S) n (localCochain A S n c) =
      localCochain A S (n+1) (d A n c) := by
  apply Subtype.ext
  change (d _ _ _).val = localRaw A S _ _ (d A n c).val
  rw [d_val, d_val, map_neg]
  exact congrArg Neg.neg (delta_localRaw A S c.val)

variable [Finite P]

/-- The cochains of the localized diagram are a localization of the
original cochains. This uses finiteness of the poset, without any choice
of bases for the endpoint modules. -/
theorem isLocalizedModule_localCochain (n : ℕ) :
    IsLocalizedModule S (localCochain A S n) := by
  let := finite_coordinates (P := P) n
  let e := (cochainEquiv (localizedDiagram A S) n).restrictScalars R
  rw [← IsLocalizedModule.comp_iff_of_bijective_left S e.toLinearMap e.bijective]
  let g := fun s : Coordinates P n => LocalizedModule.mkLinearMap S (A.obj s.1)
  let f : (∀ s : Coordinates P n, A.obj s.1) →ₗ[R]
      (∀ s : Coordinates P n, LocalizedModule S (A.obj s.1)) :=
    LinearMap.pi fun s => (g s).comp (LinearMap.proj s)
  have hf : IsLocalizedModule S f := IsLocalizedModule.pi S g
  exact IsLocalizedModule.of_linearEquiv_right S f (cochainEquiv A n)

/-- Base change for relative cochains over a finite poset. -/
def localizedCochainEquiv (n : ℕ) :
    LocalizedModule S (Cochain A n) ≃ₗ[Localization S] Cochain (localizedDiagram A S) n :=
  let := isLocalizedModule_localCochain A S n
  (IsLocalizedModule.iso S (localCochain A S n)).extendScalarsOfIsLocalization S (Localization S)

/-- The comparison between the two localizations intertwines the differentials. -/
theorem localizedCochainEquiv_d (n : ℕ) (c : LocalizedModule S (Cochain A n)) :
    localizedCochainEquiv A S (n+1) (LocalizedModule.map S (d A n) c) =
      d (localizedDiagram A S) n (localizedCochainEquiv A S n c) := by
  let := isLocalizedModule_localCochain A S n
  let := isLocalizedModule_localCochain A S (n+1)
  let e := IsLocalizedModule.iso S (localCochain A S (n+1))
  have hm : IsLocalizedModule.map S (localCochain A S n) (localCochain A S (n+1))
      (d A n) = (d (localizedDiagram A S) n).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext S (localCochain A S n) (localCochain A S (n+1))
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
    exact (d_localCochain A S z).symm
  change e (LocalizedModule.map S (d A n) c) = _
  rw [LocalizedModule.coe_map_eq (localCochain A S n) (localCochain A S (n+1)), hm]
  exact e.apply_symm_apply _

/-- Transport the prism for a cut moving the top on the localized diagram
to a contraction of the localized cochain complex in every degree. -/
theorem contractsThrough_of_localized_cut (T : Cut (localizedDiagram A S))
    (hT : T.f ⊤ ≠ ⊤) (k : ℕ) :
    ContractsThrough (M := fun n => LocalizedModule S (Cochain A n))
      (localize (M := fun n => Cochain A n) (d A) S) k := by
  let e := localizedCochainEquiv A S
  refine ⟨fun n => (e n).symm.toLinearMap.comp
    ((T.homotopy n).comp (e (n+1)).toLinearMap), ?_, ?_⟩
  · intro c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, localize, e,
      localizedCochainEquiv_d, T.homotopy_d_zero hT, LinearEquiv.symm_apply_apply]
  · intro i _ c
    apply (e (i+1)).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, localize, e, map_add,
      localizedCochainEquiv_d, LinearEquiv.apply_symm_apply, T.contraction hT]

end Localization
end
end Dolega.Exact
