import StanleyConj.Hook21BddOptimal
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Supports and a common displacement for the hook subdivision

For §6 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), choose a
rational displacement outside every proper subspace spanned by a
subset of the projected columns. An independent support representing
that vector has exactly as many labels as the dimension.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Subdivision

open Finset

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℚ V]

omit [DecidableEq I] in
/-- A coefficient vector vanishes outside a finite set exactly when
its support lies in that set. -/
theorem active_subset {x : I → ℚ} {F : Finset I} :
    active x ⊆ F ↔ ∀ i ∉ F, x i = 0 := by
  simp only [Finset.subset_iff, mem_active]
  exact forall_congr' fun _ => not_imp_comm

/-- Extension of coordinates on a support by zero. -/
def extend (F : Finset I) : (F → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun x i := if hi : i ∈ F then x ⟨i, hi⟩ else 0
  map_add' x y := by ext i; by_cases hi : i ∈ F <;> simp [hi]
  map_smul' a x := by ext i; by_cases hi : i ∈ F <;> simp [hi]

/-- The extension has no active coordinates outside the given set. -/
theorem active_extend (F : Finset I) (x : F → ℚ) : active (extend F x) ⊆ F := by
  exact active_subset.mpr fun i hi => by simp [extend, hi]

/-- Restricting to a set containing the support and extending by
zero recovers the original vector. -/
theorem extend_eq {F : Finset I} {x : I → ℚ} (h : active x ⊆ F) :
    extend F (fun i => x i) = x := by
  ext i
  by_cases hi : i ∈ F
  · simp [extend, hi]
  · simp [extend, hi, active_subset.mp h i hi]

omit [Fintype I] in
/-- Extension by zero preserves all coefficients on the set. -/
theorem extend_injective (F : Finset I) : Function.Injective (extend F) := by
  intro x y h
  ext i
  simpa [extend, i.property] using congrFun h i.val

variable (A : (I → ℚ) →ₗ[ℚ] V)

/-- A displacement is generic if every support capable of representing
it with arbitrary rational coefficients spans the whole space. -/
def Generic (b : V) : Prop :=
  ∀ F : Finset I, ∀ w : I → ℚ, active w ⊆ F → A w = b →
    Function.Surjective (A.comp (extend F))

/-- A finite family of proper rational subspaces cannot cover a vector
space over the rationals. This supplies one direction for all cones. -/
theorem exists_generic : ∃ b, Generic A b := by
  have : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  let R := fun F : Finset I => LinearMap.range (A.comp (extend F))
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun F : {F // R F ≠ ⊤} => R F.1) (fun F => F.2)
  refine ⟨b, fun F w hw he => LinearMap.range_eq_top.mp ?_⟩
  by_contra hne
  apply hb ⟨F, hne⟩
  exact ⟨fun i => w i, by rw [LinearMap.comp_apply, extend_eq hw, he]⟩

variable {A}

/-- An independent support has injective coefficient map. -/
theorem Independent.injective {F : Finset I} (h : Independent A F) :
    Function.Injective (A.comp (extend F)) := by
  intro x y he
  exact extend_injective F (h.unique (active_extend F x) (active_extend F y) he)

/-- A generic displacement supported on independent columns forces
the support to have full cardinality. -/
theorem Generic.card {b : V} (hb : Generic A b) {F : Finset I} (hF : Independent A F)
    {w : I → ℚ} (hw : active w ⊆ F) (he : A w = b) :
    F.card = Module.finrank ℚ V := by
  let e := LinearEquiv.ofBijective (A.comp (extend F)) ⟨hF.injective, hb F w hw he⟩
  simpa [Module.finrank_pi] using e.finrank_eq

end UnionCorr.Zeta.HookFan.Subdivision
