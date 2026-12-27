import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Nakayama
import Mathlib.Analysis.Complex.Basic

/-!
# A local differential criterion for the hook parametrization

For the étaleness assertion in Codex, `bdd_hook_germ.md` at `52e4bc7`,
§2 after (7), we apply the Jacobi–Zariski exact sequence in Mathlib to a
local ring formally smooth over the ground field. It suffices to give
generators for the pulled-back differentials whose images agree with a
basis modulo the maximal ideal.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal.Local

open TensorProduct KaehlerDifferential IsLocalRing

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B]

/-- For a formally smooth parameter ring over the field, bijectivity
of the map on absolute differentials gives formal étaleness over the
chart. The two vanishing conditions follow by Jacobi–Zariski exactness. -/
theorem formallyEtale_of_bijective [Algebra.FormallySmooth ℂ B]
    (h : Function.Bijective (mapBaseChange ℂ A B)) : Algebra.FormallyEtale A B := by
  constructor
  · suffices ∀ x : Ω[B⁄A], x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨y,rfl⟩ := map_surjective ℂ A B x
    exact (exact_mapBaseChange_map ℂ A B y).mpr (h.2 y)
  · suffices ∀ x : Algebra.H1Cotangent A B, x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    have hx : Algebra.H1Cotangent.δ ℂ A B x = 0 := by
      apply h.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ℂ A B _).mpr ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ℂ A B x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

/-- Absolute differentials after extension to the parameter ring. -/
def dBase (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra A B]
    (x : A) : B ⊗[A] Ω[A⁄ℂ] := 1 ⊗ₜ[A] D ℂ A x

section
omit [Algebra ℂ B] [IsScalarTower ℂ A B]

/-- The base-changed derivative is additive. -/
theorem dBase_add (x y : A) : dBase A B (x+y) = dBase A B x + dBase A B y := by
  rw [dBase, map_add, tmul_add]
  rfl

/-- Product rule with scalars in the target ring. -/
theorem dBase_mul (x y : A) :
    dBase A B (x*y) = algebraMap A B x • dBase A B y + algebraMap A B y • dBase A B x := by
  simp only [dBase, Derivation.leibniz, tmul_add, TensorProduct.tmul_smul,
    IsScalarTower.algebraMap_smul]

/-- A submodule containing all base-changed differentials is the whole module. -/
theorem dBase_span (M : Submodule B (B ⊗[A] Ω[A⁄ℂ]))
    (hM : ∀ x, dBase A B x ∈ M) : ⊤ ≤ M := by
  have hm : ∀ y : Ω[A⁄ℂ], 1 ⊗ₜ[A] y ∈ M := by
    intro y
    have hy : y ∈ Submodule.span A (Set.range (D ℂ A)) := by
      rw [span_range_derivation]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨x,rfl⟩ := hy; exact hM x
    | zero => rw [tmul_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [tmul_add]; exact M.add_mem hx hy
    | smul a y _ hy =>
      rw [TensorProduct.tmul_smul]
      exact (M.restrictScalars A).smul_mem a hy
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact M.zero_mem
  | tmul b y =>
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using M.smul_mem b (hm y)
  | add x y hx hy => exact M.add_mem hx hy

variable [IsLocalRing B]

/-- The part divisible by the maximal ideal in a module over a local ring. -/
abbrev higher (B M : Type) [CommRing B] [IsLocalRing B] [AddCommGroup M] [Module B M] :=
  maximalIdeal B • (⊤ : Submodule B M)

/-- A linear map onto a finite module is surjective if it is onto after
reduction by the maximal ideal. -/
theorem onto {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    [Module.Finite B N] (f : M →ₗ[B] N)
    (h : ⊤ ≤ LinearMap.range f ⊔ higher B N) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (Module.finite_def.mp inferInstance)
    (by rw [jacobson_eq_maximalIdeal _ bot_ne_top]) h

end

variable [IsLocalRing B]

/-- A system of differential generators on the chart that gives a
basis on the parameter side modulo the maximal ideal certifies formal
étaleness. No regularity of the chart is assumed. -/
theorem formallyEtale_of_generators [Algebra.FormallySmooth ℂ B] [IsNoetherianRing B]
    [Algebra.FiniteType ℂ A] {τ : Type} [Fintype τ]
    (b : Module.Basis τ B Ω[B⁄ℂ]) (g : τ → A)
    (hs : ∀ x, dBase A B x ∈ Submodule.span B (Set.range (dBase A B ∘ g)) ⊔
      higher B (B ⊗[A] Ω[A⁄ℂ]))
    (ht : ∀ j, D ℂ B (algebraMap A B (g j)) - b j ∈ higher B Ω[B⁄ℂ]) :
    Algebra.FormallyEtale A B := by
  let U := b.constr B (dBase A B ∘ g)
  let V := mapBaseChange ℂ A B
  have : Module.Finite B Ω[B⁄ℂ] := Module.Finite.of_basis b
  have hu : Function.Surjective U := by
    apply onto
    apply dBase_span
    have hle : Submodule.span B (Set.range (dBase A B ∘ g)) ≤ LinearMap.range U := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨b i, b.constr_basis B _ i⟩
    exact fun x => (sup_le_sup_right hle _) (hs x)
  have hv : Function.Surjective (V.comp U) := by
    apply onto
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have h : D ℂ B (algebraMap A B (g j)) ∈ LinearMap.range (V.comp U) := by
      refine ⟨b j, ?_⟩
      rw [LinearMap.comp_apply, show U (b j) = dBase A B (g j) from b.constr_basis B _ j]
      unfold V dBase
      rw [mapBaseChange_tmul, one_smul, map_D]
    exact Submodule.mem_sup.mpr ⟨_,h,_,Submodule.neg_mem _ (ht j),by abel⟩
  have hi := IsNoetherian.injective_of_surjective_endomorphism (V.comp U) hv
  apply formallyEtale_of_bijective
  refine ⟨?_,fun y => ?_⟩
  · intro x y hxy
    obtain ⟨x,rfl⟩ := hu x
    obtain ⟨y,rfl⟩ := hu y
    exact congrArg U (hi hxy)
  · obtain ⟨x,hx⟩ := hv y
    exact ⟨U x,hx⟩

open MvPolynomial

omit [Algebra ℂ B] [IsScalarTower ℂ A B] [IsLocalRing B] in
/-- Differentials of all polynomials in a generating list belong to
the span of the individual differentials, after base change. -/
theorem dBase_aeval {τ : Type} (g : τ → A) (f : MvPolynomial τ ℂ) :
    dBase A B (aeval g f) ∈ Submodule.span B (Set.range (dBase A B ∘ g)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dBase]
  | add f g hf hg => rw [map_add, dBase_add]; exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X, dBase_mul]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
      (Submodule.smul_mem _ _ hf)

omit [Algebra ℂ B] [IsScalarTower ℂ A B] in
/-- The differential of a function vanishing to second order is
zero in the cotangent fibre. -/
theorem dBase_square {R : Type} [CommRing R] (q : R →+* A) (I : Ideal R)
    (hi : ∀ f ∈ I, algebraMap A B (q f) ∈ maximalIdeal B)
    {f : R} (hf : f ∈ I^2) : dBase A B (q f) ∈ higher B (B ⊗[A] Ω[A⁄ℂ]) := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [map_mul, dBase_mul]
    exact add_mem (Submodule.smul_mem_smul (hi x hx) Submodule.mem_top)
      (Submodule.smul_mem_smul (hi y hy) Submodule.mem_top)
  · rw [map_add, dBase_add]
    exact add_mem hx hy

omit [Algebra ℂ B] in
/-- The square of the maximal ideal is killed by every derivation
after reduction of its values modulo the maximal ideal. -/
theorem deriv_square {K : Type} [CommRing K] [Algebra K B]
    {x : B} (hx : x ∈ maximalIdeal B ^ 2) : D K B x ∈ higher B Ω[B⁄K] := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem_smul ha Submodule.mem_top)
      (Submodule.smul_mem_smul hb Submodule.mem_top)
  · rw [map_add]
    exact add_mem ha hb

end SymFun.HookRibbon.Nodal.Local
