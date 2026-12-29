import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Rational singular cohomology with compact support

We use cochains vanishing on simplices disjoint from some compact set,
with the ordinary alternating coboundary. This model makes no use of
constructible functions or a choice of affine coordinates. See Hatcher,
*Algebraic Topology* (2002), §3.3, p. 243, “Cohomology with Compact
Supports”, https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=252.
A cochain is specified by its values on the free singular generators.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace CompactSupportEuler
variable (X : Type) [TopologicalSpace X]

/-- Continuous maps from the real topological simplex to the space. -/
abbrev Simplex (n : SimplexCategory) := SimplexCategory.toTop₀.obj n ⟶ TopCat.of X

/-- A compact set must work simultaneously for all singular simplices. -/
def cochains (n : SimplexCategory) : Submodule ℚ (Simplex X n → ℚ) where
  carrier := {c | ∃ K : Set X, IsCompact K ∧ ∀ σ : Simplex X n,
    (∀ t, σ t ∉ K) → c σ = 0}
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro c d ⟨K,hK,hc⟩ ⟨L,hL,hd⟩
    refine ⟨K ∪ L, hK.union hL, fun σ h => ?_⟩
    rw [Pi.add_apply, hc σ (fun t ht => h t (.inl ht)),
      hd σ (fun t ht => h t (.inr ht)), add_zero]
  smul_mem' := by
    rintro a c ⟨K,hK,hc⟩
    exact ⟨K,hK,fun σ h => by rw [Pi.smul_apply,hc σ h,smul_zero]⟩

/-- Precomposition preserves the support condition with the same compact set. -/
def restrict {n m : SimplexCategory} (f : n ⟶ m) :
    cochains X n →ₗ[ℚ] cochains X m where
  toFun c := ⟨fun σ => c.val (SimplexCategory.toTop₀.map f ≫ σ), by
    obtain ⟨K,hK,hc⟩ := c.property
    exact ⟨K,hK,fun σ h => hc _ (fun t => h (SimplexCategory.toTop₀.map f t))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cosimplicial rational vector space of compactly supported cochains. -/
def singular : CosimplicialObject (ModuleCat ℚ) where
  obj n := ModuleCat.of ℚ ↥(cochains X n)
  map f := ModuleCat.ofHom (restrict X f)
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext σ
    change c.val (SimplexCategory.toTop₀.map (𝟙 n) ≫ σ) = c.val σ
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext σ
    change c.val (SimplexCategory.toTop₀.map (f ≫ g) ≫ σ) =
      c.val (SimplexCategory.toTop₀.map f ≫ SimplexCategory.toTop₀.map g ≫ σ)
    rw [Functor.map_comp, Category.assoc]

/-- The usual alternating sum of restrictions to faces. -/
def d (n : ℕ) : cochains X ⦋n⦌ →ₗ[ℚ] cochains X ⦋n + 1⦌ :=
  (AlternatingCofaceMapComplex.objD (singular X) n).hom

/-- Two successive coboundaries compose to zero. -/
theorem d_squared (n : ℕ) : (d X (n+1)).comp (d X n) = 0 := by
  have h := congrArg ModuleCat.Hom.hom
    (AlternatingCofaceMapComplex.d_squared (singular X) n)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- Coboundaries in degree zero vanish, since this is unreduced cohomology. -/
def boundaries : (n : ℕ) → Submodule ℚ ↥(cochains X ⦋n⦌)
  | 0 => ⊥
  | n+1 => LinearMap.range (d X n)

/-- Dimension of cycles modulo boundaries, pulling back the latter
along the inclusion to regard them as a submodule of cycles. -/
def quotientRank {V : Type} [AddCommGroup V] [Module ℚ V] (Z B : Submodule ℚ V) : ℕ :=
  Module.finrank ℚ (Z ⧸ (B.comap Z.subtype))

/-- Rational compactly supported Betti number in degree n. -/
def betti (n : ℕ) := quotientRank (LinearMap.ker (d X n)) (boundaries X n)

/-- Alternating sum of the dimensions of compactly supported cohomology.
Only used for spaces of finite cohomological type. Outside that domain
the totalizations of finrank and finsum have no intended meaning. -/
def euler : ℤ := ∑ᶠ n : ℕ, (-1 : ℤ)^n * (betti X n : ℤ)

/-- A singular simplex constant at a point. -/
def point (n : ℕ) (x : X) : Simplex X ⦋n⦌ :=
  TopCat.ofHom (ContinuousMap.const _ x)

variable [Finite X] [DiscreteTopology X]

/-- On a finite discrete space every simplex is constant and the entire
space is compact, so every degree is a copy of the functions on X. -/
def evalPoints (n : ℕ) : cochains X ⦋n⦌ ≃ₗ[ℚ] (X → ℚ) where
  toFun c x := c.val (point X n x)
  invFun f := ⟨fun σ => f (σ (Classical.arbitrary _)), Set.univ,
    isCompact_univ, fun _ h => (h (Classical.arbitrary _) trivial).elim⟩
  left_inv c := by
    apply Subtype.ext
    funext σ
    change c.val (point X n (σ (Classical.arbitrary _))) = c.val σ
    apply congrArg c.val
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    exact PreconnectedSpace.constant inferInstance σ.hom.continuous
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Alternating sum of the signs of m successive terms. -/
def signs (m : ℕ) : ℤ := ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ)

/-- Adding an initial face reverses all the other signs. -/
theorem signs_succ (m : ℕ) : signs (m+1) = 1 - signs m := by
  simp [signs, Fin.sum_univ_succ, pow_succ, sub_eq_add_neg]

/-- All faces of a constant simplex have the same value. -/
theorem eval_d (n : ℕ) (c : cochains X ⦋n⦌) :
    evalPoints X (n+1) (d X n c) = signs (n+2) • evalPoints X n c := by
  have hd : d X n = ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
      restrict X (SimplexCategory.δ i) := by
    unfold d AlternatingCofaceMapComplex.objD
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  rw [hd, LinearMap.sum_apply, map_sum, signs, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, map_zsmul]
  rfl

/-- A quotient by all cycles has dimension zero. -/
theorem quotientRank_self {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (Z : Submodule ℚ V) : quotientRank Z Z = 0 := by
  unfold quotientRank
  rw [Submodule.comap_subtype_self]
  have h := (⊤ : Submodule ℚ Z).finrank_quotient_add_finrank
  simpa using h

/-- With every cochain closed and no boundaries we obtain the whole space. -/
theorem quotientRank_top_bot {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : quotientRank (⊤ : Submodule ℚ V) ⊥ = Module.finrank ℚ V := by
  unfold quotientRank
  have he : Submodule.comap (⊤ : Submodule ℚ V).subtype (⊥ : Submodule ℚ V) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)
  rw [he]
  simpa using (⊥ : Submodule ℚ ↥(⊤ : Submodule ℚ V)).finrank_quotient_add_finrank

/-- Consecutive alternating face sums are zero and one in some order. -/
theorem signs_cases (m : ℕ) : signs m = 0 ∨ signs m = 1 := by
  induction m with
  | zero => simp [signs]
  | succ m ih => rw [signs_succ]; omega

/-- All positive degrees are exact on a finite discrete space. -/
theorem betti_succ (n : ℕ) : betti X (n+1) = 0 := by
  let := Fintype.ofFinite X
  let := Module.Finite.equiv (evalPoints X (n+1)).symm
  have h : boundaries X (n+1) = LinearMap.ker (d X (n+1)) := by
    apply le_antisymm
    · rintro _ ⟨c,rfl⟩
      exact LinearMap.congr_fun (d_squared X n) c
    · intro c hc
      have he := congrArg (evalPoints X (n+2)) (LinearMap.mem_ker.mp hc)
      rw [eval_d, map_zero, show n+1+2 = n+2+1 by omega, signs_succ] at he
      rcases signs_cases (n+2) with h | h
      · simp [h] at he
        have hz : c = 0 := (evalPoints X (n+1)).injective (by rw [he,map_zero])
        rw [hz]
        exact Submodule.zero_mem _
      · refine ⟨(evalPoints X n).symm (evalPoints X (n+1) c), ?_⟩
        apply (evalPoints X (n+1)).injective
        rw [eval_d,h,one_smul,LinearEquiv.apply_symm_apply]
  unfold betti
  rw [h,quotientRank_self]

/-- Finite discrete spaces have compactly supported Euler characteristic
equal to their cardinality, including the empty space. -/
theorem euler_finite : euler X = (Nat.card X : ℤ) := by
  let := Fintype.ofFinite X
  let := Module.Finite.equiv (evalPoints X 0).symm
  have h : d X 0 = 0 := by
    apply LinearMap.ext
    intro c
    apply (evalPoints X 1).injective
    rw [eval_d, show signs (0+2) = 0 by simp [signs, Fin.sum_univ_succ], zero_smul]
    exact (map_zero _).symm
  unfold euler
  rw [finsum_eq_single _ 0 (by
    intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [betti_succ])]
  simp [betti,h,boundaries,quotientRank_top_bot,(evalPoints X 0).finrank_eq,
    Nat.card_eq_fintype_card]

end CompactSupportEuler
