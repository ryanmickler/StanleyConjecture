import StanleyConj.UnionKoszulComplex
import Mathlib.Algebra.Homology.Homotopy

/-!
# Contraction on the coordinate Koszul complex

Multiplication by an ambient polynomial on the source and target of a
coefficient Hom gives homotopic endomorphisms of its coordinate cochain
complex. A scalar in the sum of the two quotient ideals therefore acts by a
null-homotopic map. Inserting a coordinate vector gives the cochain form of
the standard Koszul contraction.
[Stacks Project, Lemma 15.29.6](https://stacks.math.columbia.edu/tag/0663).
-/

open CategoryTheory MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

variable {R V E : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
variable (D : V →ₗ[R] Module.End R E)

/-- In degree zero, inserting a vector after the Koszul differential acts on
the coefficient by the corresponding operator. This is the endpoint of the
contraction homotopy on the nonnegative cochain complex. -/
theorem koszul_insert_zero (v : V) (a : V [⋀^Fin 0]→ₗ[R] E) :
    (koszulCochainDifferential D 0 a).curryLeft v = (D v).compAlternatingMap a := by
  apply AlternatingMap.ext
  intro w
  change koszulCochainDifferential D 0 a (Fin.cons v w) = D v (a w)
  simp [koszulCochainDifferential_apply, Fin.removeNth_zero]

/-- Cartan's contraction identity in positive degree. Inserting a vector and
applying the Koszul differential in the two possible orders adds to the
action of that vector on coefficients. The omitted-argument terms cancel
in pairs because their signs differ by one index. -/
theorem koszul_insert_succ (v : V) (n : ℕ) (a : V [⋀^Fin (n+1)]→ₗ[R] E) :
    koszulCochainDifferential D n (a.curryLeft v) + (koszulCochainDifferential D (n+1) a).curryLeft v =
      (D v).compAlternatingMap a := by
  apply AlternatingMap.ext
  intro w
  change koszulCochainDifferential D n (a.curryLeft v) w +
    koszulCochainDifferential D (n+1) a (Fin.cons v w) = D v (a w)
  rw [koszulCochainDifferential_apply, koszulCochainDifferential_apply, Fin.sum_univ_succ (n := n+1)]
  have hr (i : Fin (n+1)) : i.succ.removeNth (Fin.cons v w : Fin (n+2) → V) = (Fin.cons v (i.removeNth w) : Fin (n+1) → V) :=
    Fin.cons_comp_succ_succAbove v w i
  have hneg (x : E) : (-1 : ℤˣ) • x = -x := by simp [Units.smul_def]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
    Fin.val_succ, pow_succ, mul_smul, hneg, smul_neg, Fin.cons_succ, hr, Finset.sum_neg_distrib]
  change _ + (D v (a w) + -∑ i : Fin (n+1), (-1 : ℤˣ) ^ (i : ℕ) • D (w i) (a.curryLeft v (i.removeNth w))) = _
  abel

/-- A coefficient endomorphism commuting with the coordinate operators induces
a cochain map. The identity follows summand by summand in the alternating
formula and holds over an arbitrary commutative ring. -/
theorem koszulCochainDifferential_comp_coeff (u : Module.End R E) (hu : ∀ v, Commute u (D v))
    (n : ℕ) (a : V [⋀^Fin n]→ₗ[R] E) :
    koszulCochainDifferential D n (u.compAlternatingMap a) = u.compAlternatingMap (koszulCochainDifferential D n a) := by
  apply AlternatingMap.ext
  intro w
  simp only [koszulCochainDifferential_apply, LinearMap.compAlternatingMap_apply, map_sum, LinearMap.map_smul_of_tower]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg _ (LinearMap.congr_fun (hu (w i)).eq _).symm

section Polynomial
variable {σ : Type*} (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R) N]
variable [IsScalarTower R (MvPolynomial σ R) M] [IsScalarTower R (MvPolynomial σ R) N]
local notation "K" => coordinateKoszulComplex (σ := σ) (R := R) M N
local notation "Dₓ" => coordinateKoszulAction (σ := σ) (R := R) M N
local notation "Vₓ" => (σ →₀ R)
local notation "Eₓ" => (M →ₗ[R] N)

/-- A coefficient operator that commutes with coordinate differences acts on
the Koszul complex by applying it to the value of each alternating cochain. -/
private def coordinateCoeffMap (u : Module.End R Eₓ) (hu : ∀ v, Commute u (Dₓ v)) : K ⟶ K where
  f n := ModuleCat.ofHom (u.compAlternatingMapₗ R)
  comm' i j hij := by
    obtain rfl : i+1=j := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    simp only [coordinateKoszulComplex, CochainComplex.of_d, ModuleCat.hom_comp]
    exact koszulCochainDifferential_comp_coeff Dₓ u hu i a

/-- Polynomial multiplication on the target of a coefficient Hom gives the
target action on each cochain. Postcomposition commutes with the differential. -/
def coordinateKoszulPost (f : MvPolynomial σ R) : K ⟶ K := by
  let u : Module.End R Eₓ := (DistribSMul.toLinearMap R N f).compRight R
  refine coordinateCoeffMap M N u fun v => ?_
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro m
  let w := Finsupp.linearCombination R (X : σ → MvPolynomial σ R) v
  change f • (w • φ m - φ (w • m)) = w • (f • φ m) - f • φ (w • m)
  rw [smul_sub, smul_comm f]

/-- Polynomial multiplication on the source of a coefficient Hom gives the
source action on each cochain. Precomposition commutes with the differential. -/
def coordinateKoszulPre (f : MvPolynomial σ R) : K ⟶ K := by
  let u : Module.End R Eₓ := (DistribSMul.toLinearMap R M f).lcomp R N
  refine coordinateCoeffMap M N u fun v => ?_
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro m
  let w := Finsupp.linearCombination R (X : σ → MvPolynomial σ R) v
  change w • φ (f • m) - φ (w • (f • m)) = w • φ (f • m) - φ (f • (w • m))
  rw [smul_comm f]

/-- For a coordinate variable the difference between target and source
multiplication is null-homotopic by insertion of its coordinate basis vector. -/
private def coordinateHomotopyX (i : σ) : Homotopy (coordinateKoszulPost (R := R) M N (X i))
    (coordinateKoszulPre (R := R) M N (X i)) := by
  let v : Vₓ := Finsupp.single i 1
  let s (n : ℕ) : (K).X (n+1) ⟶ (K).X n :=
    ModuleCat.ofHom ((LinearMap.applyₗ v).comp AlternatingMap.curryLeftLinearMap)
  let h (a b : ℕ) : (K).X a ⟶ (K).X b :=
    if e : a = b+1 then eqToHom (congrArg (K).X e) ≫ s b else 0
  have hs (n : ℕ) : h (n+1) n = s n := by simp [h]
  have hv (φ : Eₓ) (m : M) : Dₓ v φ m = (X (R := R) i) • φ m - φ ((X (R := R) i) • m) := by
    simp [coordinateKoszulAction_apply, v]
  refine { hom := h, zero := fun a b hh => dif_neg (fun e => hh e.symm), comm := ?_ }
  intro n
  cases n with
  | zero =>
    rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex, add_zero, hs]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a₀
    let a : Vₓ [⋀^Fin 0]→ₗ[R] Eₓ := a₀
    apply AlternatingMap.ext
    intro w
    apply LinearMap.ext
    intro m
    have H := congrArg (fun b : Vₓ [⋀^Fin 0]→ₗ[R] Eₓ => b w m) (koszul_insert_zero Dₓ v a)
    change (X (R := R) i) • a w m = ((koszulCochainDifferential Dₓ 0 a).curryLeft v) w m + a w ((X (R := R) i) • m)
    exact sub_eq_iff_eq_add.mp (H.trans (hv (a w) m)).symm
  | succ n =>
    rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex, hs, hs]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a₀
    let a : Vₓ [⋀^Fin (n+1)]→ₗ[R] Eₓ := a₀
    apply AlternatingMap.ext
    intro w
    apply LinearMap.ext
    intro m
    have H := congrArg (fun b : Vₓ [⋀^Fin (n+1)]→ₗ[R] Eₓ => b w m) (koszul_insert_succ Dₓ v n a)
    have H' := sub_eq_iff_eq_add.mp (H.trans (hv (a w) m)).symm
    have hd (k : ℕ) : (K).d k (k+1) = ModuleCat.ofHom (koszulCochainDifferential Dₓ k) :=
      by simp [coordinateKoszulComplex]
    rw [hd, hd]
    change _ = ((koszulCochainDifferential Dₓ (n+1) a).curryLeft v) w m +
      (koszulCochainDifferential Dₓ n (a.curryLeft v)) w m + a w ((X (R := R) i) • m)
    rw [add_comm (((koszulCochainDifferential Dₓ (n+1) a).curryLeft v) w m)]
    exact H'

/-- Cochain maps of the coordinate complex agree when their coefficient maps
agree on every input at every tuple of coordinate directions. -/
private theorem coordinate_map_ext (f g : K ⟶ K)
    (h : ∀ n (a : Vₓ [⋀^Fin n]→ₗ[R] Eₓ) (w : Fin n → Vₓ) (m : M),
      (fun c : Vₓ [⋀^Fin n]→ₗ[R] Eₓ => c w m) ((f.f n).hom a) =
      (fun c : Vₓ [⋀^Fin n]→ₗ[R] Eₓ => c w m) ((g.f n).hom a)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun a => AlternatingMap.ext fun w => LinearMap.ext fun m => h n a w m)

/-- Source and target multiplication by a polynomial on the coordinate
Koszul complex are chain homotopic. The homotopy for a variable inserts
its coordinate direction. Sums and compositions of homotopies extend the
identity to all polynomials, implementing the diagonal relations in every degree.
See the Koszul homotopy in the [Stacks Project, Tag 0663](https://stacks.math.columbia.edu/tag/0663). -/
theorem nonempty_coordinateKoszulHomotopy (f : MvPolynomial σ R) :
    Nonempty (Homotopy (coordinateKoszulPost M N f) (coordinateKoszulPre M N f)) := by
  let post := coordinateKoszulPost (σ := σ) (R := R) M N
  let pre := coordinateKoszulPre (σ := σ) (R := R) M N
  induction f using MvPolynomial.induction_on with
  | C c =>
    apply Nonempty.intro ∘ Homotopy.ofEq
    apply coordinate_map_ext
    intro n a w m
    change (C c : MvPolynomial σ R) • a w m = a w ((C c : MvPolynomial σ R) • m)
    rw [C_eq_algebraMap, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]
  | add f g hf hg =>
    obtain ⟨hf⟩ := hf
    obtain ⟨hg⟩ := hg
    have hp : post (f+g) = post f + post g :=
      coordinate_map_ext _ _ _ _ fun n a w m => add_smul f g (a w m)
    have hq : pre (f+g) = pre f + pre g := by
      apply coordinate_map_ext
      intro n a w m
      change a w ((f+g) • m) = a w (f • m) + a w (g • m)
      rw [add_smul, map_add]
    change Nonempty (Homotopy (post _) (pre _))
    rw [hp,hq]
    exact ⟨hf.add hg⟩
  | mul_X f i hf =>
    obtain ⟨hf⟩ := hf
    have hp : post (f * X i) = post f ≫ post (X i) := by
      apply coordinate_map_ext
      intro n a w m
      change (f * X i) • a w m = X (R := R) i • f • a w m
      rw [mul_comm, mul_smul]
    have hq : pre (f * X i) = pre f ≫ pre (X i) := by
      apply coordinate_map_ext
      intro n a w m
      change a w ((f * X i) • m) = a w (f • X (R := R) i • m)
      rw [mul_smul]
    change Nonempty (Homotopy (post _) (pre _))
    rw [hp, hq]
    exact ⟨(hf.compRight _).trans ((coordinateHomotopyX (R := R) M N i).compLeft _)⟩

/-- A base scalar in the sum of two polynomial quotient ideals acts by a
null-homotopic map on their coordinate Koszul complex. Write the scalar as
an output relation plus an input relation. Target multiplication by the first
is homotopic to source multiplication by it, which vanishes. -/
theorem coordinateKoszul_scalar_nullhomotopic (I J : Ideal (MvPolynomial σ R)) (c : R)
    (hc : C c ∈ I ⊔ J) :
    let K₀ := coordinateKoszulComplex (σ := σ) (R := R) (MvPolynomial σ R ⧸ I) (MvPolynomial σ R ⧸ J)
    Nonempty (Homotopy (c • 𝟙 K₀) 0) := by
  intro K₀
  let M₀ := MvPolynomial σ R ⧸ I
  let N₀ := MvPolynomial σ R ⧸ J
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc
  obtain ⟨h⟩ := nonempty_coordinateKoszulHomotopy M₀ N₀ a
  have h₁ : coordinateKoszulPost M₀ N₀ a = c • 𝟙 K₀ := by
    apply coordinate_map_ext
    intro n t w m
    change Ideal.Quotient.mk J a * t w m = c • t w m
    have he : Ideal.Quotient.mk J a = algebraMap R N₀ c := by
      change _ = Ideal.Quotient.mk J (C c)
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
    rw [he]
    exact (Algebra.smul_def c (t w m : N₀)).symm
  have h₂ : coordinateKoszulPre M₀ N₀ a = 0 := by
    apply coordinate_map_ext
    intro n t w m
    change t w (Ideal.Quotient.mk I a * m) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul, map_zero]
  exact ⟨h₁ ▸ h₂ ▸ h⟩

end Polynomial

end
end UnionCorr.Isospectral
