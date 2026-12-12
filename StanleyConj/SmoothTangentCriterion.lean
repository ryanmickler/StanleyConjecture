import StanleyConj.SmoothOneHook
import StanleyConj.WGAEmptyChart

/-!
# A tangent-space criterion for smoothness of the union correspondence

An upper bound of `2|λ|` for the dimension of the Zariski tangent space at `I_T ∈ 𝔏` implies
`SmoothAtDim (μ, ν, λ) (2|λ|)`. The lower bound on the local Krull dimension makes the
local ring regular. Its tangent cone ideal is then exactly the ideal of its tangent space.
This criterion uses neither Claim K nor a Littlewood–Richardson coefficient identity.

`statementS_iff_onUnion_and_tanAt_isotropic` gives the exact reduction of (S) to point
membership and isotropy. `smoothAtDim_of_lrCoeff_eq_one_of_bot` proves (S) for an empty
input partition.
-/

open MvPolynomial Module

namespace UnionCorr

namespace SmoothLag

open WGA

/-- A linear form vanishing on the tangent space at zero is the linear
part of some polynomial of the given ideal. -/
theorem exists_eq_linearPart {σ : Type} [Fintype σ] [DecidableEq σ]
    {J : Ideal (MvPolynomial σ ℂ)} {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous 1)
    (hvan : ∀ z ∈ tanAt J 0, eval z f = 0) :
    ∃ g ∈ J, homogeneousComponent 1 g = f := by
  let D := (J.restrictScalars ℂ).map (derivAt (0 : σ → ℂ))
  have hD : derivAt 0 f ∈ D := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D),
      Submodule.mem_dualAnnihilator]
    intro z hz
    rw [derivAt_zero_apply, homogeneousComponent_of_mem hf, if_pos rfl]
    exact hvan z hz
  obtain ⟨g, hg, hgf⟩ := hD
  refine ⟨g, hg, MvPolynomial.funext fun z => ?_⟩
  rw [← derivAt_zero_apply, hgf, derivAt_zero_apply, homogeneousComponent_of_mem hf, if_pos rfl]

/-- At a regular local ring, the tangent cone ideal is the ideal of the Zariski tangent
space. The inclusion in the vanishing ideal follows from `lowForm_mem_span_linParts`, and
the reverse inclusion follows from linear duality on the space of differentials. -/
theorem mem_tangentConeIdeal_iff_of_regular {σ : Type} [Fintype σ] [DecidableEq σ]
    {J : Ideal (MvPolynomial σ ℂ)} (hJ : J ≤ WGA.ptIdeal (0 : σ → ℂ))
    (hreg : IsRegularLocalRing (LocQuot J 0)) (f : MvPolynomial σ ℂ) :
    f ∈ tangentConeIdeal J ↔ ∀ z ∈ tanAt J 0, eval z f = 0 := by
  constructor
  · intro hf z hz
    apply RingHom.mem_ker.mp
    refine (Ideal.span_le.mpr ?_ : tangentConeIdeal J ≤ RingHom.ker (eval z)) hf
    rintro _ ⟨g, hg, rfl⟩
    refine (Ideal.span_le.mpr ?_ : Ideal.span
      ((fun g => homogeneousComponent 1 g) '' (J : Set (MvPolynomial σ ℂ))) ≤
        RingHom.ker (eval z)) (Cor44Init.lowForm_mem_span_linParts J hJ hreg hg)
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← derivAt_zero_apply]
    exact mem_tanAt.mp hz p hp
  · intro h
    refine (Ideal.span_le.mpr ?_) (mem_span_linForms_of_vanishing (tanAt J 0) h)
    rintro _ ⟨h₁, hvan⟩
    obtain ⟨g, hg, rfl⟩ := exists_eq_linearPart h₁ hvan
    have hg0 : constantCoeff g = 0 := by
      simpa only [eval_zero] using (mem_ptIdeal.mp (hJ hg))
    exact StairTC.FreeAux.homogeneousComponent_mem_tangentConeIdeal J hg (StairTC.mem_degGe_one hg0)

/-- The coordinate ring of the vanishing ideal of a linear subspace has a
linear presentation on as many variables as the dimension of that subspace. -/
theorem linearIso_of_vanishing {σ : Type} [Fintype σ] [DecidableEq σ]
    (W : Submodule ℂ (σ → ℂ)) {J : Ideal (MvPolynomial σ ℂ)}
    (hJ : ∀ f, f ∈ J ↔ ∀ z ∈ W, eval z f = 0) :
    ∃ e : (MvPolynomial σ ℂ ⧸ J) ≃ₐ[ℂ]
        (MvPolynomial (Fin (finrank ℂ W)) ℂ ⧸ ⊥), IsLinearIso e := by
  let b := Module.finBasis ℂ W
  let A := W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let B := b.equivFun.toLinearMap ∘ₗ W.projectionOnto W' hW'
  have hBA (z : Fin (finrank ℂ W) → ℂ) : B (A z) = z := by
    change b.equivFun (W.projectionOnto W' hW' (b.equivFun.symm z)) = z
    rw [Submodule.projectionOnto_apply_left, LinearEquiv.apply_symm_apply]
  have hA : LinearMap.range A = W := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (b.equivFun.symm x).2
    · intro hz
      exact ⟨b.equivFun ⟨z, hz⟩, by simp [A]⟩
  let F := Window.pullLin A
  have hEval (z : Fin (finrank ℂ W) → ℂ) (p : MvPolynomial σ ℂ) :
      eval z (F p) = eval (A z) p := Cor44.eval_pullLin A z p
  have hF : Function.Surjective F := by
    intro p
    refine ⟨Window.pullLin B p, MvPolynomial.funext fun z => ?_⟩
    rw [hEval, Cor44.eval_pullLin, hBA]
  have hker : J = RingHom.ker F := by
    ext f
    rw [hJ, RingHom.mem_ker]
    constructor
    · intro h
      exact MvPolynomial.funext fun z => by
        rw [hEval, map_zero]
        exact h _ (b.equivFun.symm z).2
    · intro h w hw
      have hw' : w ∈ LinearMap.range A := by rwa [hA]
      obtain ⟨z, rfl⟩ := hw'
      rw [← hEval, h, map_zero]
  refine ⟨(Ideal.quotientEquivAlgOfEq ℂ hker).trans
      ((Ideal.quotientKerAlgEquivOfSurjective hF).trans (AlgEquiv.quotientBot _ _).symm), ?_⟩
  intro v
  refine ⟨F (X v), ?_, ?_⟩
  · rw [show F = Window.pullLin A from rfl, Cor44.pullLin_X]
    exact Cor44.lp_isHomogeneous _
  · rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.trans_apply,
      Ideal.quotientKerAlgEquivOfSurjective_mk, AlgEquiv.quotientBot_symm_mk]

end SmoothLag

namespace StanleySmooth

open WGA KTT

/-- At a size-matched triple on the union correspondence, a bound of `2|λ|` on the
Zariski tangent dimension proves smoothness in the form `SmoothAtDim`. -/
theorem smoothAtDim_of_finrank_tanAt_le {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    (h : finrank ℂ (tanAt (unionIdeal μ ν lam) 0) ≤ 2 * lam.size) :
    SmoothAtDim (μ, ν, lam) (2 * lam.size) := by
  classical
  let J := unionIdeal μ ν lam
  have hJ : J ≤ WGA.ptIdeal (0 : TVar μ ν lam → ℂ) := fun g hg =>
    WGA.mem_ptIdeal.mpr (by rw [eval_zero]; exact hon g hg)
  have hlo := unionDimLowerBound μ ν lam hs hon
  have hhi := SmoothLag.ringKrullDim_locQuot_le J 0 hJ
  have hfin : finrank ℂ (tanAt J 0) = 2 * lam.size := by
    have hl := hlo.trans hhi
    exact le_antisymm h (by exact_mod_cast hl)
  have hdim : ringKrullDim (LocQuot J 0) = (2 * lam.size : ℕ) :=
    le_antisymm (by simpa only [hfin] using hhi) hlo
  have := isLocalRing_locQuot hJ
  have : IsNoetherianRing (Localization.AtPrime (WGA.ptIdeal (0 : TVar μ ν lam → ℂ))) :=
    IsLocalization.isNoetherianRing (WGA.ptIdeal (0 : TVar μ ν lam → ℂ)).primeCompl _ inferInstance
  have hreg : IsRegularLocalRing (LocQuot J 0) := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [finrank_cotangent_eq_finrank_tanAt, hfin, hdim]
  have hlin := SmoothLag.linearIso_of_vanishing (tanAt J 0)
    (SmoothLag.mem_tangentConeIdeal_iff_of_regular hJ hreg)
  rw [hfin] at hlin
  exact hlin

/-- An upper bound on the tangent space, for example the common kernel of the
differentials of selected equations of `𝔏`, suffices if its dimension is at most `2|λ|`. -/
theorem smoothAtDim_of_tanAt_le {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    {E : Submodule ℂ (TVar μ ν lam → ℂ)}
    (hE : tanAt (unionIdeal μ ν lam) 0 ≤ E) (hdim : finrank ℂ E ≤ 2 * lam.size) :
    SmoothAtDim (μ, ν, lam) (2 * lam.size) :=
  smoothAtDim_of_finrank_tanAt_le hs hon ((Submodule.finrank_mono hE).trans hdim)

/-- Differentiating the three chart ideals gives the three Hilbert tangent constraints. -/
theorem tanAt_chartIdealT_le_vT (μ ν lam : YoungDiagram) :
    tanAt (chartIdealT μ ν lam) 0 ≤ vT μ ν lam := by
  intro z hz
  have hz' := mem_tanAt.mp hz
  rw [mem_vT]
  refine ⟨(tangentLinearParts μ _).mpr ?_, (tangentLinearParts ν _).mpr ?_,
    (tangentLinearParts lam _).mpr ?_⟩
  · intro f hf
    have h := hz' _ (Ideal.mem_sup_left (Ideal.mem_sup_left
      (Ideal.mem_map_of_mem (rename Sum.inl) hf)))
    simpa only [SmoothLag.derivAt_zero_apply, ← rename_homogeneousComponent, eval_rename, comp1]
      using h
  · intro f hf
    have h := hz' _ (Ideal.mem_sup_left (Ideal.mem_sup_right
      (Ideal.mem_map_of_mem (rename (Sum.inr ∘ Sum.inl)) hf)))
    simpa only [SmoothLag.derivAt_zero_apply, ← rename_homogeneousComponent, eval_rename, comp2,
      Function.comp_assoc] using h
  · intro f hf
    have h := hz' _ (Ideal.mem_sup_right
      (Ideal.mem_map_of_mem (rename (Sum.inr ∘ Sum.inr)) hf))
    simpa only [SmoothLag.derivAt_zero_apply, ← rename_homogeneousComponent, eval_rename, comp3,
      Function.comp_assoc] using h

/-- Every tangent vector of the reduced union at zero satisfies the linearized
chart equations of the three Hilbert schemes. -/
theorem tanAt_union_le_vT (μ ν lam : YoungDiagram) :
    tanAt (unionIdeal μ ν lam) 0 ≤ vT μ ν lam :=
  fun _ hz => tanAt_chartIdealT_le_vT μ ν lam (mem_tanAt.mpr fun g hg =>
    mem_tanAt.mp hz g (chartIdealT_le_unionIdeal μ ν lam hg))

/-- The Zariski tangent space of the reduced union at `z` is isotropic
for the product trace form `ω_μ + ω_ν - ω_λ`. We use the full tangent
space even when `z` is fixed by scaling one coordinate. -/
def Horn.IsotropicAt (μ ν lam : YoungDiagram) (z : TVar μ ν lam → ℂ) : Prop :=
  ∀ v ∈ tanAt (unionIdeal μ ν lam) z, ∀ w ∈ tanAt (unionIdeal μ ν lam) z,
    sympT μ ν lam v w = 0

/-- At a size-matched monomial point on the correspondence, smoothness
is equivalent to isotropy of the Zariski tangent space. The forward
direction uses the Lagrangian property at smooth points. In the reverse
direction, isotropy bounds the dimension by half the ambient dimension,
and `unionDimLowerBound` gives equality. This is the criterion used in
§4 of `notes/smoothness_horn_resolvent.md` (11 December 2026). -/
theorem smoothAtDim_iff_tanAt_isotropic {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) :
    SmoothAtDim (μ, ν, lam) (2 * lam.size) ↔ Horn.IsotropicAt μ ν lam 0 := by
  classical
  unfold Horn.IsotropicAt
  constructor
  · intro h
    obtain ⟨W, -, -, hWI, hWz⟩ := exists_subspace_of_smoothAtDim h
    rw [SmoothLag.tanAt_zero_eq hon W hWI]
    exact fun z hz z' hz' => sympT_tcZero hs hon h ((hWz z).mpr hz) ((hWz z').mpr hz')
  · intro h
    apply smoothAtDim_of_finrank_tanAt_le hs hon
    have hle := tanAt_union_le_vT μ ν lam
    have hdim := Isotropic.finrank_add_le_of_pairing (sympL μ ν lam)
      (L₂ := tanAt (unionIdeal μ ν lam) 0)
      (fun w hw => sympT_nondeg (hle hw)) hle h
    rw [finrank_vT] at hdim
    omega

/-- Statement (S) is equivalent to membership and isotropy of the Zariski tangent
space at each multiplicity-one triple. Both are explicit in this equivalence, so it
does not use Claim K to establish membership. -/
theorem statementS_iff_onUnion_and_tanAt_isotropic :
    StatementS ↔ ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 →
      OnUnion μ ν lam ∧ Horn.IsotropicAt μ ν lam 0 := by
  constructor
  · intro h μ ν lam hc
    have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
    obtain ⟨d, hd⟩ := h μ ν lam hc
    have hon := LinCone.onUnion_of_smoothAtDim hd
    have hdim := (tangentCone_lagrangian μ ν lam hs hon d hd).1
    exact ⟨hon, (smoothAtDim_iff_tanAt_isotropic hs hon).mp (hdim ▸ hd)⟩
  · intro h μ ν lam hc
    have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
    obtain ⟨hon, hiso⟩ := h μ ν lam hc
    exact ⟨2 * lam.size, (smoothAtDim_iff_tanAt_isotropic hs hon).mpr hiso⟩

/-- At a triple where the origin belongs to `unionSet` itself, the tangent space is
isotropic by `SmoothLag.sympT_eq_zero_of_mem_unionSet`. -/
theorem smoothAtDim_of_zero_mem_unionSet {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size)
    (h : (0 : TVar μ ν lam → ℂ) ∈ unionSet μ ν lam) :
    SmoothAtDim (μ, ν, lam) (2 * lam.size) := by
  have hon : OnUnion μ ν lam := fun f hf => by
    rw [← eval_zero]
    exact (mem_vanishingIdeal_iff.mp hf) 0 h
  exact (smoothAtDim_iff_tanAt_isotropic hs hon).mpr
    (fun _ hz _ hz' => SmoothLag.sympT_eq_zero_of_mem_unionSet hs h hz hz')

/-- If the first partition is empty, the union correspondence at `(∅, λ; λ)` is smooth.
The monomial point belongs to `unionSet` because the ideal of the empty subscheme is the
unit ideal. -/
theorem smoothAtDim_bot_left (lam : YoungDiagram) :
    SmoothAtDim (⊥, lam, lam) (2 * lam.size) := by
  refine smoothAtDim_of_zero_mem_unionSet (by simp [YoungDiagram.size]) ?_
  refine ⟨WGA.Empty.isChartPoint_bot _, mat0_comm lam, mat0_comm lam, ?_, ?_⟩
  · rw [WGA.Empty.pointIdeal_bot, top_sup_eq]
  · rw [WGA.Empty.pointIdeal_bot, top_inf_eq]
    rfl

/-- If the second partition is empty, the union correspondence at `(λ, ∅; λ)` is smooth. -/
theorem smoothAtDim_bot_right (lam : YoungDiagram) :
    SmoothAtDim (lam, ⊥, lam) (2 * lam.size) := by
  refine smoothAtDim_of_zero_mem_unionSet (by simp [YoungDiagram.size]) ?_
  refine ⟨mat0_comm lam, WGA.Empty.isChartPoint_bot _, mat0_comm lam, ?_, ?_⟩
  · rw [WGA.Empty.pointIdeal_bot, sup_top_eq]
  · rw [WGA.Empty.pointIdeal_bot, inf_top_eq]
    rfl

/-- Statement (S) when either input partition is empty. Schur orthonormality forces the
other input partition to equal `λ`. -/
theorem smoothAtDim_of_lrCoeff_eq_one_of_bot {μ ν lam : YoungDiagram}
    (hc : lrCoeff μ ν lam = 1) (h : μ = ⊥ ∨ ν = ⊥) :
    SmoothAtDim (μ, ν, lam) (2 * lam.size) := by
  classical
  rcases h with rfl | rfl
  · rw [lrCoeff, SchurFacts.schur_bot, one_mul,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal] at hc
    split at hc
    · subst ν
      exact smoothAtDim_bot_left lam
    · norm_num at hc
  · rw [lrCoeff, SchurFacts.schur_bot, mul_one,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal] at hc
    split at hc
    · subst μ
      exact smoothAtDim_bot_right lam
    · norm_num at hc

end StanleySmooth

end UnionCorr
