import StanleyConj.UnionFilteredHilbert

/-!
# Additivity of finite differences of jet characters

A short exact sequence need not stay exact modulo powers of the ideal.
Writing N for the image in M, its defect in degree n is the quotient of
N ∩ IⁿM by IⁿN. Artin–Rees makes the induced filtration stable. The
equivariant Hilbert–Serre recurrence then annihilates the character of
the defect in all sufficiently large degrees.
-/

open Filter LinearMap
namespace UnionCorr.FilteredTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R M : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable [Module ℂ M] [IsScalarTower ℂ R M]
variable {I : Ideal R} {T : M →ₗ[ℂ] M} {ι : Type*} {x : ι → R} {w : ι → ℂ}

/-- At a fixed torus element, multiplication by each coordinate `x i`
intertwines the module operator with its multiple by the character `w i`. -/
abbrev Scales (x : ι → R) (w : ι → ℂ) (T : M →ₗ[ℂ] M) : Prop :=
  ∀ i y, T (x i • y) = w i • (x i • T y)

/-- If the operator scales multiplication by generators of the ideal,
it preserves the ideal times each invariant submodule. The statement
requires no eigenbasis of the module. -/
theorem preserves_smul (hx : Ideal.span (Set.range x) = I) (hT : Scales x w T)
    {P : Submodule R M} (hp : Preserves T P) : Preserves T (I • P) := by
  intro y hy
  refine Submodule.smul_induction_on hy ?_ (fun a b ha hb => by
    rw [map_add]; exact Submodule.add_mem _ ha hb)
  intro r hr
  rw [← hx] at hr
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨i, rfl⟩ := h
    intro z hz
    rw [hT]
    exact (I • P).smul_of_tower_mem _ (Submodule.smul_mem_smul
      (hx ▸ Ideal.subset_span (Set.mem_range_self i)) (hp z hz))
  | zero => simp
  | add a b _ _ ha hb =>
    intro z hz
    rw [add_smul, map_add]
    exact Submodule.add_mem _ (ha z hz) (hb z hz)
  | smul a b _ hb =>
    intro z hz
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hb _ (P.smul_mem a hz)

/-- The entire ideal-adic filtration of an invariant submodule is
preserved when the coordinate multiplications have specified characters. -/
theorem invariant_powers (hx : Ideal.span (Set.range x) = I) (hT : Scales x w T)
    {P : Submodule R M} (hp : Preserves T P) : Invariant T (I.stableFiltration P) := by
  intro n
  change Preserves T (I ^ n • P)
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact preserves_smul hx hT ih

/-- The sequence of traces on the quotients by `IⁿM`. Index zero is the
zero quotient, and index one gives the fibre when `I` is the point ideal. -/
def jetTraces (hx : Ideal.span (Set.range x) = I) (hT : Scales x w T) (n : ℕ) : ℂ :=
  pieceTrace (T := T) (P := ⊤) (fun _ _ => Submodule.mem_top)
    (invariant_powers hx hT (P := ⊤) (fun _ _ => Submodule.mem_top) n)

/-- The finite jet condition used for the trace comparison. It is enough
to check finite-dimensionality of the base ring jets for finite modules. -/
def FiniteJets (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M] : Prop :=
  ∀ n : ℕ, Module.Finite ℂ (Piece (⊤ : Submodule R M) (I ^ n • (⊤ : Submodule R M)))

variable {A C : Type*} [AddCommGroup A] [Module R A] [Module ℂ A] [IsScalarTower ℂ R A]
variable [AddCommGroup C] [Module R C] [Module ℂ C] [IsScalarTower ℂ R C]
variable {S : A →ₗ[ℂ] A} {U : C →ₗ[ℂ] C}

/-- A short exact sequence has a precise defect on jets. The trace of
the middle jet minus the two outer traces is the negative of the trace
on the kernel of the first map after reduction modulo `Iⁿ`. -/
theorem jetTraces_defect (hx : Ideal.span (Set.range x) = I)
    (hS : Scales x w S) (hT : Scales x w T) (hU : Scales x w U)
    (f : A →ₗ[R] M) (g : M →ₗ[R] C)
    (hi : Function.Injective f) (he : f.range = g.ker) (hg : Function.Surjective g)
    (hf : ∀ a, T (f a) = f (S a)) (hcomm : ∀ m, U (g m) = g (T m))
    (hA : FiniteJets I A) (hM : FiniteJets I M)
    (n : ℕ) (hk : Preserves T (f.range ⊓ I ^ n • (⊤ : Submodule R M)))
    (hb : Preserves T (I ^ n • f.range)) :
    jetTraces hx hT n - jetTraces hx hS n = jetTraces hx hU n - pieceTrace hk hb := by
  have hN : Preserves T f.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨S a, (hf a).symm⟩
  have ha : Preserves S (⊤ : Submodule R A) := fun _ _ => Submodule.mem_top
  have hm : Preserves T (⊤ : Submodule R M) := fun _ _ => Submodule.mem_top
  have hc : Preserves U (⊤ : Submodule R C) := fun _ _ => Submodule.mem_top
  have hm' : Preserves T (I ^ n • (⊤ : Submodule R M)) := invariant_powers hx hT hm n
  have hsum : Preserves T (I ^ n • (⊤ : Submodule R M) ⊔ f.range) := by
    intro y hy
    obtain ⟨a, ha', b, hb', rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hm' _ ha')) (Submodule.mem_sup_right (hN _ hb'))
  have hin (a : A) (_ : a ∈ (⊤ : Submodule R A)) :
      f a ∈ I ^ n • f.range ↔ a ∈ I ^ n • (⊤ : Submodule R A) := by
    rw [← Submodule.map_top, ← Submodule.map_smul'', ← Submodule.mem_comap,
      Submodule.comap_map_eq_of_injective hi]
  have hr : I ^ n • f.range ⊔ (⊤ : Submodule R A).map f = f.range := by
    rw [Submodule.map_top, sup_eq_right.mpr Submodule.smul_le_right]
  have hout (m : M) (_ : m ∈ (⊤ : Submodule R M)) :
      g m ∈ I ^ n • (⊤ : Submodule R C) ↔ m ∈ I ^ n • (⊤ : Submodule R M) ⊔ f.range := by
    rw [← LinearMap.range_eq_top.mpr hg, ← Submodule.map_top, ← Submodule.map_smul'',
      ← Submodule.mem_comap, Submodule.comap_map_eq, he]
  have ha' := pieceTrace_of_map ha (invariant_powers hx hS ha n) hN hb f 1
    (fun a => by rw [one_smul, hf]) hin hr
  have hc' := pieceTrace_of_map hm hsum hc (invariant_powers hx hU hc n) g 1
    (fun m => by rw [one_smul, hcomm]) hout (by rw [Submodule.map_top, LinearMap.range_eq_top.mpr hg, sup_top_eq])
  let := hA n
  let := hM n
  let := Module.Finite.equiv (pieceEquivOfMap f hin hr)
  have hid : f.range.map (LinearMap.id : M →ₗ[R] M) = f.range := Submodule.map_id _
  have hs : Preserves T (I ^ n • (⊤ : Submodule R M) ⊔ f.range.map (LinearMap.id : M →ₗ[R] M)) :=
    hid.symm ▸ hsum
  have e := pieceTrace_difference hN hb hm hm' LinearMap.id 1
    (fun _ => (one_smul ℂ _).symm) Submodule.smul_le_right le_top le_top
    (Submodule.smul_mono le_rfl le_top) hk hs
  simp only [one_mul] at ha' hc' e
  unfold jetTraces
  rw [← ha', hc']
  simpa only [Submodule.map_id] using e


/-- The coordinate differences restore additivity of the jet characters
in high degree for any equivariant short exact sequence of finite modules
over a Noetherian complex algebra with finite-dimensional jets. By
Artin–Rees (Stacks Project, Lemma 10.51.2, https://stacks.math.columbia.edu/tag/00IN),
the induced filtration on the image is stable. Applying the equivariant
recurrence to its quotient by the intrinsic filtration removes the error
without assuming exactness on jets. -/
theorem difference_jetTraces_short_exact [IsNoetherianRing R] [Module.Finite R M] [Fintype ι]
    (hx : Ideal.span (Set.range x) = I) (hw : ∀ i, w i ≠ 0)
    (hS : Scales x w S) (hT : Scales x w T) (hU : Scales x w U)
    (f : A →ₗ[R] M) (g : M →ₗ[R] C)
    (hi : Function.Injective f) (he : f.range = g.ker) (hg : Function.Surjective g)
    (hf : ∀ a, T (f a) = f (S a)) (hcomm : ∀ m, U (g m) = g (T m))
    (hA : FiniteJets I A) (hM : FiniteJets I M) :
    ∀ᶠ n in atTop, difference w Finset.univ (jetTraces hx hT) n =
      difference w Finset.univ (jetTraces hx hS) n + difference w Finset.univ (jetTraces hx hU) n := by
  let F := I.trivialFiltration f.range ⊓ I.stableFiltration (⊤ : Submodule R M)
  let G := I.stableFiltration f.range
  have hF : F.Stable := (I.stableFiltration_stable (⊤ : Submodule R M)).of_le inf_le_right
  have hle : G ≤ F := fun _ => le_inf Submodule.smul_le_right (Submodule.smul_mono le_rfl le_top)
  have hN : Preserves T f.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨S a, (hf a).symm⟩
  have a : Invariant T F := fun n y hy => ⟨hN y hy.1,
    invariant_powers hx hT (P := ⊤) (fun _ _ => Submodule.mem_top) n y hy.2⟩
  have b : Invariant T G := invariant_powers hx hT hN
  have hfin (n : ℕ) : Module.Finite ℂ (Piece (F.N n) (G.N n)) := by
    let := hA n
    have hin (v : A) (_ : v ∈ (⊤ : Submodule R A)) :
        f v ∈ I ^ n • f.range ↔ v ∈ I ^ n • (⊤ : Submodule R A) := by
      rw [← Submodule.map_top, ← Submodule.map_smul'', ← Submodule.mem_comap,
        Submodule.comap_map_eq_of_injective hi]
    have hr : I ^ n • f.range ⊔ (⊤ : Submodule R A).map f = f.range := by
      rw [Submodule.map_top, sup_eq_right.mpr Submodule.smul_le_right]
    let : Module.Finite ℂ (Piece f.range (G.N n)) := Module.Finite.equiv (pieceEquivOfMap f hin hr)
    exact Module.Finite.of_injective _ (inclusion_injective (show F.N n ≤ f.range from inf_le_left) (G.N n))
  have hseq : (fun k => jetTraces hx hT k - 1 * jetTraces hx hS k) =
      (fun k => jetTraces hx hU k - 1 * intervalTraces a b k) := by
    funext k
    rw [one_mul, one_mul]
    exact jetTraces_defect hx hS hT hU f g hi he hg hf hcomm hA hM k (a k) (b k)
  filter_upwards [difference_intervalTraces_eventually_zero x w hx hw hT Finset.univ F G hF
    hle a b hfin (fun i hi => (hi (Finset.mem_univ i)).elim)] with n hn
  have h := congrArg (fun z => difference w Finset.univ z n) hseq
  rw [difference_sub_mul, difference_sub_mul, hn, one_mul, mul_zero, sub_zero] at h
  exact (sub_eq_iff_eq_add'.mp h)

end
end UnionCorr.FilteredTrace
