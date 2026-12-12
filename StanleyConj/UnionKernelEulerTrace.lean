import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Alternating traces on the affine union kernel

The Hopf trace formula evaluates the character of a derived fibre on its
finite complex of cochains. The proof splits the two vector-space sequences
for cycles and boundaries. Boundary traces in consecutive degrees cancel.
See C. Wendl, *Topology I–III*, Theorem 40.5 (Hopf trace formula),
[lecture notes](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=318).
-/

open CategoryTheory
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Trace is additive across a short exact sequence of finite-dimensional
complex vector spaces for endomorphisms commuting with both structure maps. -/
theorem trace_short_exact {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    (i : A →ₗ[ℂ] B) (q : B →ₗ[ℂ] C) (hi : Function.Injective i)
    (he : i.range = q.ker) (hq : Function.Surjective q)
    (a : A →ₗ[ℂ] A) (b : B →ₗ[ℂ] B) (c : C →ₗ[ℂ] C)
    (h₁ : ∀ x, b (i x) = i (a x)) (h₂ : ∀ x, q (b x) = c (q x)) :
    LinearMap.trace ℂ B b = LinearMap.trace ℂ A a + LinearMap.trace ℂ C c := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hqs (x : C) : q (s x) = x := LinearMap.congr_fun hs x
  have hri (x : A) : r (i x) = x := LinearMap.congr_fun hr x
  let k := r.comp (LinearMap.id - s.comp q)
  have hki (x : A) : k (i x) = x := by
    have hz : i x ∈ q.ker := he.le ⟨x,rfl⟩
    change r (i x - s (q (i x))) = x
    rw [hz, map_zero, sub_zero, hri]
  have hsum : b = i.comp (a.comp k) + (b.comp s).comp q := by
    ext x
    have h : x - s (q x) ∈ q.ker := by simp [LinearMap.mem_ker, hqs]
    obtain ⟨y, hy⟩ := he.symm ▸ h
    have hx : x = i y + s (q x) := by rw [hy, sub_add_cancel]
    change b x = i (a (r (x - s (q x)))) + b (s (q x))
    rw [← hy, hri, ← h₁, ← map_add, ← hx]
  rw [hsum, map_add, LinearMap.trace_comp_comm' (a.comp k) i, LinearMap.trace_comp_comm' q (b.comp s)]
  congr 1
  · exact congrArg (LinearMap.trace ℂ A) (LinearMap.ext fun x => congrArg a (hki x))
  · exact congrArg (LinearMap.trace ℂ C) (LinearMap.ext fun x => (h₂ (s x)).trans (congrArg c (hqs x)))

/-- A commuting square induces the target operator on the range of its
horizontal map. Its trace accounts for one boundary space in the Hopf formula. -/
private def boundaryOperator {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (d : A →ₗ[ℂ] B) (a : A →ₗ[ℂ] A) (b : B →ₗ[ℂ] B) (h : ∀ x, b (d x) = d (a x)) :
    d.range →ₗ[ℂ] d.range :=
  b.restrict fun _ ⟨x,hx⟩ => hx ▸ ⟨a x, (h x).symm⟩

/-- The trace on the middle term of a short complex is the sum of the
homology trace and the traces on its incoming and outgoing boundaries. -/
private theorem trace_shortComplex (S : ShortComplex (ModuleCat ℂ)) (F : S ⟶ S)
    [FiniteDimensional ℂ S.X₁] [FiniteDimensional ℂ S.X₂] [FiniteDimensional ℂ S.X₃] :
    LinearMap.trace ℂ _ F.τ₂.hom = LinearMap.trace ℂ _ (ShortComplex.homologyMap F).hom +
      LinearMap.trace ℂ _ (boundaryOperator S.f.hom F.τ₁.hom F.τ₂.hom
        (fun x => (congrArg (fun u : S.X₁ ⟶ S.X₂ => u x) F.comm₁₂).symm)) +
      LinearMap.trace ℂ _ (boundaryOperator S.g.hom F.τ₂.hom F.τ₃.hom
        (fun x => (congrArg (fun u : S.X₂ ⟶ S.X₃ => u x) F.comm₂₃).symm)) := by
  let Z := S.g.hom.ker
  have j : S.f.hom.range ≤ S.g.hom.ker := LinearMap.range_le_ker_iff.mpr (ModuleCat.hom_ext_iff.mp S.zero)
  let inc : S.f.hom.range →ₗ[ℂ] Z := Submodule.inclusion j
  let π : Z →ₗ[ℂ] S.homology := (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom
  have hπ : π = (S.moduleCatHomologyIso.inv).hom.comp S.moduleCatToCycles.range.mkQ :=
    ModuleCat.hom_ext_iff.mp S.moduleCatCyclesIso_inv_π
  have hp : Function.Surjective π := by
    exact (ModuleCat.epi_iff_surjective (S.moduleCatCyclesIso.inv ≫ S.homologyπ)).mp inferInstance
  let := Module.Finite.of_surjective π hp
  have hj : inc.range = π.ker := by
    have hk : π.ker = S.moduleCatToCycles.range := by
      ext x
      change π x = 0 ↔ _
      rw [hπ]
      exact (map_eq_zero_iff S.moduleCatHomologyIso.inv.hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)).trans (Submodule.Quotient.mk_eq_zero _)
    rw [hk]
    ext x
    constructor
    · rintro ⟨⟨_,y,hy⟩, rfl⟩
      exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨S.f y, y,rfl⟩,rfl⟩
  have h₁ (x : S.X₁) : F.τ₂ (S.f x) = S.f (F.τ₁ x) :=
    (congrArg (fun u : S.X₁ ⟶ S.X₂ => u x) F.comm₁₂).symm
  have h₂ (x : S.X₂) : F.τ₃ (S.g x) = S.g (F.τ₂ x) :=
    (congrArg (fun u : S.X₂ ⟶ S.X₃ => u x) F.comm₂₃).symm
  let z : Z →ₗ[ℂ] Z := F.τ₂.hom.restrict fun x hx => by
    change S.g (F.τ₂ x) = 0
    rw [← h₂, show S.g x = 0 from hx, map_zero]
  have hz : ModuleCat.ofHom z ≫ S.moduleCatCyclesIso.inv =
      S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap F := by
    rw [← cancel_mono S.iCycles]
    simp only [Category.assoc, S.moduleCatCyclesIso_inv_iCycles, ShortComplex.cyclesMap_i,
      S.moduleCatCyclesIso_inv_iCycles_assoc]
    rfl
  have hnat : ModuleCat.ofHom z ≫ (S.moduleCatCyclesIso.inv ≫ S.homologyπ) =
      (S.moduleCatCyclesIso.inv ≫ S.homologyπ) ≫ ShortComplex.homologyMap F := by
    rw [← Category.assoc, hz, Category.assoc, ← ShortComplex.homologyπ_naturality, Category.assoc]
  have hc := trace_short_exact Z.subtype S.g.hom.rangeRestrict Subtype.val_injective
    (by rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]) S.g.hom.surjective_rangeRestrict
    z F.τ₂.hom (boundaryOperator _ _ _ h₂) (fun _ => rfl) (fun x => Subtype.ext (h₂ x).symm)
  have hh := trace_short_exact inc π (Submodule.inclusion_injective j) hj hp
    (boundaryOperator _ _ _ h₁) z (ShortComplex.homologyMap F).hom (fun _ => rfl)
    (fun x => congrArg (fun u : S.moduleCatLeftHomologyData.K ⟶ S.homology => u x) hnat)
  rw [hc, hh, add_comm (LinearMap.trace ℂ _ (boundaryOperator _ _ _ h₁))]

variable (K : ChainComplex (ModuleCat ℂ) ℕ) (F : K ⟶ K)

/-- The trace carried by the image of a differential. This same space is
an outgoing boundary in one degree and an incoming boundary in the next. -/
private def boundaryTrace (i j : ℕ) : ℂ :=
  LinearMap.trace ℂ _ (boundaryOperator (K.d i j).hom (F.f i).hom (F.f j).hom
    (fun x => (congrArg (fun u : K.X i ⟶ K.X j => u x) (F.comm i j)).symm))

/-- A zero differential contributes zero boundary trace, even at an endpoint
of a nonnegative complex. -/
private theorem boundaryTrace_zero {i j : ℕ} (h : K.d i j = 0) : boundaryTrace K F i j = 0 := by
  have hr : (K.d i j).hom.range = ⊥ := by rw [h]; exact LinearMap.range_zero
  let : Subsingleton (K.d i j).hom.range := Submodule.subsingleton_iff_eq_bot.mpr hr
  unfold boundaryTrace
  rw [Subsingleton.elim (boundaryOperator _ _ _ _) 0, map_zero]

/-- The local trace balance for one degree of the complex. The endpoint
convention uses the shape's zero differential out of degree zero. -/
private theorem trace_balance (hf : ∀ n, Module.Finite ℂ (K.X n)) (n : ℕ) :
    LinearMap.trace ℂ _ (F.f n).hom = LinearMap.trace ℂ _ (HomologicalComplex.homologyMap F n).hom +
      boundaryTrace K F ((ComplexShape.down ℕ).prev n) n + boundaryTrace K F n ((ComplexShape.down ℕ).next n) := by
  let : Module.Finite ℂ (K.sc n).X₁ := hf _
  let : Module.Finite ℂ (K.sc n).X₂ := hf _
  let : Module.Finite ℂ (K.sc n).X₃ := hf _
  exact trace_shortComplex (K.sc n) ((HomologicalComplex.shortComplexFunctor _ _ n).map F)

/-- Hopf's trace formula through degree `N` for a nonnegative complex of
finite-dimensional complex vector spaces. A zero term in degree `N+1`
closes the upper end of the alternating sum. -/
theorem alternating_trace_eq_homology (hf : ∀ n, Module.Finite ℂ (K.X n)) (N : ℕ)
    (hN : Limits.IsZero (K.X (N+1))) :
    ∑ n ∈ Finset.range (N+1), (-1 : ℂ)^n * LinearMap.trace ℂ _ (F.f n).hom =
      ∑ n ∈ Finset.range (N+1), (-1 : ℂ)^n * LinearMap.trace ℂ _ (HomologicalComplex.homologyMap F n).hom := by
  let C := fun n => LinearMap.trace ℂ _ (F.f n).hom
  let H := fun n => LinearMap.trace ℂ _ (HomologicalComplex.homologyMap F n).hom
  let B := fun n => boundaryTrace K F (n+1) n
  have hz : C 0 = H 0 + B 0 := by
    have h := trace_balance K F hf 0
    rw [ChainComplex.prev, ChainComplex.next_nat_zero, boundaryTrace_zero K F (K.shape 0 0 (by decide)), add_zero] at h
    exact h
  have hs (n : ℕ) : C (n+1) = H (n+1) + B (n+1) + B n := by
    simpa only [C, H, B, ChainComplex.prev, ChainComplex.next_nat_succ] using trace_balance K F hf (n+1)
  have hp (k : ℕ) : ∑ n ∈ Finset.range (k+1), (-1 : ℂ)^n * C n =
      (∑ n ∈ Finset.range (k+1), (-1 : ℂ)^n * H n) + (-1 : ℂ)^k * B k := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      conv_lhs => rw [Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [hs, pow_succ]
      ring
  have ht : B N = 0 := boundaryTrace_zero K F (hN.eq_of_src _ _)
  simpa only [C, H, ht, mul_zero, add_zero] using hp N

end
end UnionCorr.Isospectral
