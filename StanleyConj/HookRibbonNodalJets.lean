import StanleyConj.WGAChartGen

/-!
# Inversion of a chart at every finite order

For the change of coordinates in Codex, `bdd_hook_germ.md` at `52e4bc7`,
§§2–3, only the *linear* substitution is split. A rational inverse of the
chart is unnecessary. We give a finite-order argument: lift an error of
order `k` by the linear section, and remove a kernel term of order `k`
using a chart equation. This compares the rings of all infinitesimal
neighbourhoods, including after imposing extra equations.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open MvPolynomial UnionCorr UnionCorr.StairTC

/-- Complex polynomial functions on an affine chart. -/
abbrev Pol (σ : Type) := MvPolynomial σ ℂ

/-- The differential of a parametrization and an ambient linear section
on coordinate rings. The section inverts the differential modulo the
initial equations of the chart `J`. -/
structure LinearChart {σ : Type} (J : Ideal (Pol σ)) (τ : Type) where
  /-- Pullback by the differential. -/
  L : Pol σ →ₐ[ℂ] Pol τ
  /-- Pullback by a linear extension of the inverse differential. -/
  G : Pol τ →ₐ[ℂ] Pol σ
  /-- Coordinate images are linear forms. -/
  linear : ∀ i, (L (X i)).IsHomogeneous 1
  /-- Section images are linear forms. -/
  section_linear : ∀ j, (G (X j)).IsHomogeneous 1
  /-- The section is an exact right inverse on the parameter side. -/
  split : ∀ f, L (G f) = f
  /-- The opposite composite fixes chart coordinates modulo the cone ideal. -/
  defect : ∀ i, X i - G (L (X i)) ∈ tangentConeIdeal J

namespace LinearChart

variable {σ τ : Type} {J : Ideal (Pol σ)} (E : LinearChart J τ)

/-- A linear substitution preserves ordinary homogeneity. -/
theorem homogeneous (L : Pol σ →ₐ[ℂ] Pol τ) (hL : ∀ i, (L (X i)).IsHomogeneous 1)
    {k : ℕ} {f : Pol σ} (hf : f.IsHomogeneous k) : (L f).IsHomogeneous k :=
  isWeightedHomogeneous_algHom (wσ := (1 : σ → ℕ)) (wτ := (1 : τ → ℕ)) L hL hf

/-- A polynomial substitution agrees to first order with the differential. -/
def Matches (F : Pol σ →ₐ[ℂ] Pol τ) : Prop :=
  ∀ i, F (X i) - E.L (X i) ∈ degGe 2

variable {F : Pol σ →ₐ[ℂ] Pol τ}

/-- Agreement on linear terms controls the error in each successive degree. -/
theorem error (h : E.Matches F) {k : ℕ} {f : Pol σ} (hf : f ∈ degGe k) :
    F f - E.L f ∈ degGe (k+1) :=
  algHom_sub_mem_degGe F E.L (fun i => mem_degGe_of_isHomogeneous (E.linear i)) h hf

/-- Substitution preserves the order filtration. -/
theorem filtered (h : E.Matches F) {k : ℕ} {f : Pol σ} (hf : f ∈ degGe k) :
    F f ∈ degGe k := by
  apply algHom_mem_degGe F _ hf
  intro i
  apply constantCoeff_of_mem_degGe_one
  have ht := add_mem (degGe_mono (by decide : 1 ≤ 2) (h i))
    (mem_degGe_of_isHomogeneous (E.linear i))
  rwa [sub_add_cancel] at ht

/-- An arbitrary polynomial has a preimage to every finite order.
At the next order the linear section lifts the current error. -/
theorem lift (h : E.Matches F) (g : Pol τ) (n : ℕ) :
    ∃ f, F f - g ∈ degGe n := by
  induction n with
  | zero => exact ⟨0, mem_degGe_zero _⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    have hg := algHom_mem_degGe E.G (fun j => constantCoeff_of_mem_degGe_one
      (mem_degGe_of_isHomogeneous (E.section_linear j))) hf
    refine ⟨f - E.G (F f - g), ?_⟩
    have he := (degGe (n+1) : Ideal (Pol τ)).neg_mem (E.error h hg)
    rw [E.split] at he
    rw [map_sub, show F f - F (E.G (F f - g)) - g =
      -(F (E.G (F f - g)) - (F f - g)) by abel]
    exact he

/-- The kernel of the linear substitution is generated on the chart
side by initial equations. -/
theorem kernel {f : Pol σ} (hf : E.L f = 0) : f ∈ tangentConeIdeal J := by
  have hm := sub_algHom_mem (tangentConeIdeal J) (E.G.comp E.L) E.defect f
  rwa [AlgHom.comp_apply, hf, map_zero, sub_zero] at hm

variable [Fintype σ] [DecidableEq σ]

/-- If a polynomial vanishes to order `n` in the parameters, it vanishes
to order `n` modulo the chart equations, provided the substitution solves
those equations to the same order. -/
theorem reflect (h : E.Matches F) (n : ℕ) (hJ : ∀ f ∈ J, F f ∈ degGe n)
    (f : Pol σ) (hf : F f ∈ degGe n) : f ∈ J ⊔ degGe n := by
  induction n with
  | zero => exact Ideal.mem_sup_right (mem_degGe_zero f)
  | succ n ih =>
    obtain ⟨j,hj,g,hg,rfl⟩ := Submodule.mem_sup.mp
      (ih (fun x hx => degGe_mono (Nat.le_succ n) (hJ x hx))
        (degGe_mono (Nat.le_succ n) hf))
    have hFg : F g ∈ degGe (n+1) := by
      rw [map_add] at hf
      simpa using (degGe (n+1) : Ideal (Pol τ)).sub_mem hf (hJ j hj)
    have hp := sub_homogeneousComponent_mem hg
    have hFc : F (homogeneousComponent n g) ∈ degGe (n+1) := by
      have ht := E.filtered h hp
      rw [map_sub] at ht
      simpa using (degGe (n+1) : Ideal (Pol τ)).sub_mem hFg ht
    have hc := homogeneousComponent_isHomogeneous n g
    have hl : E.L (homogeneousComponent n g) = 0 := by
      have ht := (degGe (n+1) : Ideal (Pol τ)).sub_mem hFc
        (E.error h (mem_degGe_of_isHomogeneous hc))
      rw [sub_sub_cancel] at ht
      have hz := homogeneousComponent_eq_zero_of_mem_degGe ht
      rwa [homogeneousComponent_of_mem (homogeneous E.L E.linear hc), ite_eq_left rfl] at hz
    have hcJ := (mem_sup_degGe_succ_iff J hc).mpr (E.kernel hl)
    refine add_mem (Ideal.mem_sup_left hj) ?_
    have he := add_mem (Ideal.mem_sup_right (S := J) hp) hcJ
    rwa [sub_add_cancel] at he

omit [Fintype σ] [DecidableEq σ] in
/-- The substitution is onto the parameter ring truncated at order `n`. -/
theorem onto (h : E.Matches F) (n : ℕ) :
    Function.Surjective ((Ideal.Quotient.mkₐ ℂ (degGe n)).comp F) := by
  intro y
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨f,hf⟩ := E.lift h g n
  exact ⟨f,Ideal.Quotient.eq.mpr hf⟩

/-- Agreement of the image ideals in a finite jet, with chart equations
killed there, is the condition for comparison after imposing more equations. -/
def JetAt (I : Ideal (Pol σ)) (K : Ideal (Pol τ)) (n : ℕ) (F : Pol σ →ₐ[ℂ] Pol τ) : Prop :=
  E.Matches F ∧ (∀ f ∈ J, F f ∈ degGe n) ∧
    K.map (Ideal.Quotient.mk (degGe n)) =
      I.map ((Ideal.Quotient.mk (degGe n)).comp F.toRingHom)

variable {I : Ideal (Pol σ)} {K : Ideal (Pol τ)}

/-- The inverse image of the parameter equations to any given order is
exactly the original ideal to that order. -/
theorem contraction (hI : J ≤ I) {n : ℕ} (h : E.JetAt I K n F) (f : Pol σ) :
    F f ∈ K ⊔ degGe n ↔ f ∈ I ⊔ degGe n := by
  let π : Pol τ →+* _ := Ideal.Quotient.mk (degGe n)
  have hm : ∀ g : Pol τ, g ∈ K ⊔ degGe n ↔ π g ∈ K.map π := by
    intro g
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    rw [Ideal.mem_map_iff_of_surjective π hπ]
    constructor
    · intro hg
      obtain ⟨k,hk,z,hz,rfl⟩ := Submodule.mem_sup.mp hg
      exact ⟨k,hk,by rw [map_add, show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,
        add_zero]⟩
    · rintro ⟨k,hk,he⟩
      have hd : g - k ∈ degGe n := Ideal.Quotient.eq.mp he.symm
      exact Submodule.mem_sup.mpr ⟨k,hk,g-k,hd,by abel⟩
  have hs : Function.Surjective (π.comp F.toRingHom) := E.onto h.1 n
  rw [hm, h.2.2, Ideal.mem_map_iff_of_surjective _ hs]
  constructor
  · rintro ⟨i,hi,he⟩
    have he' : F (f-i) ∈ degGe n := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp he.symm
    have ht : f-i ∈ I ⊔ degGe n :=
      (sup_le_sup_right hI _) (E.reflect h.1 n h.2.1 _ he')
    simpa using add_mem ht (Ideal.mem_sup_left (T := degGe n) hi)
  · intro hf
    obtain ⟨i,hi,g,hg,rfl⟩ := Submodule.mem_sup.mp hf
    refine ⟨i,hi,?_⟩
    change π (F i) = π (F (i+g))
    rw [map_add, map_add, show π (F g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (E.filtered h.1 hg), add_zero]

/-- A chart inversion to order `n` gives an algebra isomorphism of the
two jet rings, also for nonreduced closed subschemes. -/
theorem jetEquiv (hI : J ≤ I) {n : ℕ} (h : E.JetAt I K n F) :
    ∃ e : (Pol σ ⧸ (I ⊔ degGe n)) ≃ₐ[ℂ] (Pol τ ⧸ (K ⊔ degGe n)),
      ∀ f, e (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (F f) := by
  let ψ := (Ideal.Quotient.mkₐ ℂ (K ⊔ degGe n)).comp F
  have hk : ∀ f : Pol σ, ψ f = 0 ↔ f ∈ I ⊔ degGe n :=
    fun f => Ideal.Quotient.eq_zero_iff_mem.trans (E.contraction hI h f)
  let P := Ideal.Quotient.liftₐ (I ⊔ degGe n) ψ (fun f hf => (hk f).mpr hf)
  have hb : Function.Bijective P := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hk f).mp hx)
    · intro y
      obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f,hf⟩ := E.lift h.1 g n
      exact ⟨Ideal.Quotient.mk _ f, Ideal.Quotient.eq.mpr (Ideal.mem_sup_right hf)⟩
  exact ⟨AlgEquiv.ofBijective P hb, fun _ => rfl⟩

variable [Fintype τ] [DecidableEq τ]

/-- For a homogeneous form the test for membership in the cone ideal
uses just the jet one order past its degree. -/
theorem cone_test (hI : J ≤ I) {n : ℕ} (h : E.JetAt I K (n+1) F)
    {f : Pol σ} (hf : f.IsHomogeneous n) :
    E.L f ∈ tangentConeIdeal K ↔ f ∈ tangentConeIdeal I := by
  rw [← mem_sup_degGe_succ_iff K (homogeneous _ E.linear hf),
    ← mem_sup_degGe_succ_iff I hf, ← E.contraction hI h]
  have he : F f - E.L f ∈ K ⊔ degGe (n+1) :=
    Ideal.mem_sup_right (E.error h.1 (mem_degGe_of_isHomogeneous hf))
  constructor
  · intro hl
    simpa using add_mem he hl
  · intro hh
    simpa using (K ⊔ degGe (n+1)).sub_mem hh he

/-- The linear substitution induces an algebra isomorphism of the
scheme-theoretic tangent cones whenever the chart substitutions solve
the comparison at each finite order. -/
theorem coneEquiv (hI : J ≤ I) (h : ∀ n, ∃ F, E.JetAt I K n F) :
    ∃ e : (Pol σ ⧸ tangentConeIdeal I) ≃ₐ[ℂ] (Pol τ ⧸ tangentConeIdeal K),
      ∀ f, e (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (E.L f) := by
  have hl : tangentConeIdeal I ≤ (tangentConeIdeal K).comap E.L := by
    rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨F,hF⟩ := h (lowDeg g+1)
    exact (E.cone_test hI hF (homogeneousComponent_isHomogeneous _ _)).mpr
      (Ideal.subset_span ⟨g,hg,rfl⟩)
  have hg : tangentConeIdeal K ≤ (tangentConeIdeal I).comap E.G := by
    rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨F,hF⟩ := h (lowDeg g+1)
    apply (E.cone_test hI hF (homogeneous E.G E.section_linear
      (homogeneousComponent_isHomogeneous (lowDeg g) g))).mp
    rw [E.split]
    exact Ideal.subset_span ⟨g,hg,rfl⟩
  have hle : tangentConeIdeal J ≤ tangentConeIdeal I :=
    Ideal.span_mono (Set.image_mono hI)
  obtain ⟨he,hs⟩ := eq_comap_of_maps (tangentConeIdeal I) (tangentConeIdeal K)
    E.L E.G (fun _ hf => hl hf) (fun _ hf => hg hf) (fun _ => E.split _)
    (fun i => hle (E.defect i))
  exact exists_quotEquiv _ _ E.L he hs

end LinearChart
end SymFun.HookRibbon.Nodal
