import StanleyConj.UnionChartTangentDimension
import StanleyConj.UnionKernelBoundary
import StanleyConj.WGAFlatLoc

/-!
# Regular local rings at the closed points of the triple Hilbert chart

In the coordinate presentation, a tangent vector restricts to the three chart
tangent vectors, which recover all its coordinates. The resulting upper bound
on embedding dimension equals the local Krull dimension at each closed point.
This proves closed-point regularity in the triple chart form of Fogarty's
theorem (Haiman 2001, Proposition 3.2.2).
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
open WGA hiding IsRegularLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 6

/-- Restricting the point and the tangent vector along a coordinate map
computes the derivative of the renamed polynomial. -/
private theorem derivAt_rename_coordinates {α β : Type} [Fintype α] [Fintype β]
    (j : α → β) (p v : β → ℂ) (f : MvPolynomial α ℂ) :
    derivAt p (rename j f) v = derivAt (p ∘ j) f (v ∘ j) := by
  classical
  have hX {ι : Type} [Fintype ι] (x u : ι → ℂ) (i : ι) :
      derivAt x (X i) u = u i := by simp [derivAt_apply, pderiv_X, Pi.single_apply]
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivAt_apply]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => simp [map_mul, rename_X, derivAt_mul, hX, hf, eval_rename, Function.comp_apply]

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "σ" => TVar μ ν lam
local notation "a" => tripleChartCoordinateMap μ ν lam

/-- Every equation of each individual Hilbert chart vanishes in the triple
coordinate ring under the corresponding coordinate inclusion. -/
private theorem chart_relations_in_triple_kernel {ρ : YoungDiagram}
    (j : ChartVar ρ → σ) (p : ChartRing ρ →ₐ[ℂ] A)
    (hj : ∀ i, a (X (j i)) = p (Ideal.Quotient.mk _ (X i))) {f : MvPolynomial (ChartVar ρ) ℂ}
    (hf : f ∈ chartIdeal ρ) : a (rename j f) = 0 := by
  have he : (a).comp (rename j) = p.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal ρ)) :=
    MvPolynomial.algHom_ext fun i => by simpa only [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk] using hj i
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf,
    map_zero] using AlgHom.congr_fun he f

/-- The tangent dimension of the triple coordinate presentation is bounded
by the sum of the three chart bounds at every complex point. -/
theorem finrank_tripleChart_tangent_le (x : A →ₐ[ℂ] ℂ) :
    Module.finrank ℂ (tanAt (RingHom.ker (a).toRingHom)
      (tripleFamilyCoordinates (x.comp (tripleChartOutput μ ν lam))
        (x.comp (tripleChartFirst μ ν lam)) (x.comp (tripleChartSecond μ ν lam)))) ≤
        2 * (μ.size + ν.size + lam.size) := by
  let z := tripleFamilyCoordinates (x.comp (tripleChartOutput μ ν lam))
    (x.comp (tripleChartFirst μ ν lam)) (x.comp (tripleChartSecond μ ν lam))
  let T := tanAt (RingHom.ker (a).toRingHom) z
  let restrictTan (ρ : YoungDiagram) (j : ChartVar ρ → σ) (p : ChartRing ρ →ₐ[ℂ] A)
      (hj : ∀ i, a (X (j i)) = p (Ideal.Quotient.mk _ (X i))) :
      T →ₗ[ℂ] tanAt (chartIdeal ρ) (z ∘ j) :=
    { toFun := fun v => ⟨v.val ∘ j, mem_tanAt.mpr fun f hf => by
        rw [← derivAt_rename_coordinates]
        exact mem_tanAt.mp v.2 _ (chart_relations_in_triple_kernel j p hj hf)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := restrictTan μ Sum.inl (tripleChartFirst μ ν lam) (fun i => by simp [tripleChartCoordinateMap]; rfl)
  let M := restrictTan ν (Sum.inr ∘ Sum.inl) (tripleChartSecond μ ν lam)
    (fun i => by simp [tripleChartCoordinateMap]; rfl)
  let N := restrictTan lam (Sum.inr ∘ Sum.inr) (tripleChartOutput μ ν lam)
    (fun i => by simp [tripleChartCoordinateMap]; rfl)
  let F := L.prod (M.prod N)
  have hinj : Function.Injective F := by
    intro v w h
    apply Subtype.ext
    funext i
    rcases i with i | i | i
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) i
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd h))) i
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd h))) i
  have he := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_prod] at he
  have hμ := finrank_chart_tangent_le (z ∘ Sum.inl) (chartHomEquiv μ (x.comp (tripleChartFirst μ ν lam))).2
  have hν := finrank_chart_tangent_le (z ∘ (Sum.inr ∘ Sum.inl)) (chartHomEquiv ν (x.comp (tripleChartSecond μ ν lam))).2
  have hl := finrank_chart_tangent_le (z ∘ (Sum.inr ∘ Sum.inr)) (chartHomEquiv lam (x.comp (tripleChartOutput μ ν lam))).2
  exact he.trans ((add_le_add hμ (add_le_add hν hl)).trans (by omega))

/-- Localizing a presented affine algebra at a rational point gives its
polynomial presentation localized at that point and then divided by its
relations. The statement allows any surjective presentation. -/
private def presentedLocalRingEquiv {B ι : Type} [CommRing B] [Algebra ℂ B]
    (π : MvPolynomial ι ℂ →ₐ[ℂ] B) (hπ : Function.Surjective π)
    (m : Ideal B) [m.IsMaximal] (z : ι → ℂ)
    (hm : ∀ f, π f ∈ m ↔ eval z f = 0) :
    LocQuot (RingHom.ker π.toRingHom) z ≃+* Localization.AtPrime m := by
  let J := RingHom.ker π.toRingHom
  let q := WGA.ptIdeal z
  let : Fact (J ≤ q) := ⟨fun f hf => (hm f).mp (by
    change π f = 0 at hf
    rw [hf]; exact m.zero_mem)⟩
  let e : (MvPolynomial ι ℂ ⧸ J) ≃+* B := (Ideal.quotientKerAlgEquivOfSurjective hπ).toRingEquiv
  have he (u : MvPolynomial ι ℂ ⧸ J) : u ∈ q.map (Ideal.Quotient.mk J) ↔ e u ∈ m := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [mk_mem_map_mk_iff]
    exact (hm f).symm
  have hs : (q.map (Ideal.Quotient.mk J)).primeCompl.map e.toMonoidHom = m.primeCompl := by
    ext b
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact fun hb => hu ((he u).mpr hb)
    · intro hb
      exact ⟨e.symm b, fun h => hb (e.apply_symm_apply b ▸ (he _).mp h), e.apply_symm_apply b⟩
  exact (quotLocEquiv q J).toRingEquiv.symm.trans
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.map (Ideal.Quotient.mk J)))
      (Localization.AtPrime m) e hs)

/-- At every closed point of the triple Hilbert chart, including a collision,
the local ring is regular. The cyclic-matrix tangent bound gives the upper
bound on cotangent dimension. The affine dimension theorem gives the reverse
bound through Krull's height theorem. This proves the closed-point conclusion
of Fogarty's theorem (Haiman 2001, Proposition 3.2.2) in the ambient charts. -/
theorem regular_tripleChart_atMaximal (m : Ideal A) [m.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime m) := by
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance
  let x := (closedPointResidueEquiv ℂ m).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  let z := tripleFamilyCoordinates (x.comp (tripleChartOutput μ ν lam))
    (x.comp (tripleChartFirst μ ν lam)) (x.comp (tripleChartSecond μ ν lam))
  let J := RingHom.ker (a).toRingHom
  have hx (b : A) : b ∈ m ↔ x b = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ((closedPointResidueEquiv ℂ m).map_eq_zero_iff).symm
  have hz (f : MvPolynomial σ ℂ) : a f ∈ m ↔ eval z f = 0 := by
    rw [hx]
    have he := AlgHom.congr_fun (comp_tripleChartCoordinateMap x) f
    simpa only [AlgHom.comp_apply, aeval_eq_eval] using congrArg (· = 0) he |>.to_iff
  let E := presentedLocalRingEquiv a (tripleChartCoordinateMap_surjective μ ν lam) m z hz
  let E' : Localization.AtPrime m ≃+* LocQuot J z := E.symm
  let : IsLocalRing (LocQuot J z) := E'.isLocalRing
  have htan := finrank_tripleChart_tangent_le x
  have hdim : ringKrullDim (LocQuot J z) = ((2 * (μ.size + ν.size + lam.size) : ℕ) : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv E).trans (ringKrullDim_tripleChart_atMaximal m)
  have hreg : IsRegularLocalRing (LocQuot J z) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hdim, finrank_cotangent_eq_finrank_tanAt]
    exact_mod_cast htan
  exact @IsRegularLocalRing.of_ringEquiv _ _ hreg _ _ E

end
end UnionCorr.Isospectral
