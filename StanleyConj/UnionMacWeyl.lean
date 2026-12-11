import StanleyConj.GenStanleyChambers
import StanleyConj.UnionFKTheorem

/-!
# Weyl invariance of the normalized Macdonald pairing

Claim K at every size-matched triple (`UnionMacAll`, Proposition C.2 of
`union_correspondence_note.tex`) identifies the Macdonald pairing divided by its signed monomial
with `corrRestrK`, the specialized cone numerator relative to the chart tangent space.
Two triples have the same normalized pairing if their `corrRestrK` values are specializations
of the same weighted ideal and their specializations differ by a compatible Weyl action.
The comparisons with that ideal are explicit hypotheses.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-- Claim K at every size-matched triple, including off the union.
This uses the existing proof of Claim K and off-union vanishing from Statement `F_K`. -/
theorem unionMacAll : UnionMacAll :=
  (unionMacAllIff (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly)).mpr
    ⟨unionMac, offUnionVanish⟩

/-- The signed monomial in Claim K. -/
def macClaimKFactor (μ ν lam : YoungDiagram) : QQt :=
  (-1) ^ lam.size * macMono macQ macT μ ν lam

/-- The signed monomial in Claim K is nonzero in the Macdonald rational function field,
so it can be used to normalize the pairing. -/
theorem macClaimKFactor_ne_zero (μ ν lam : YoungDiagram) :
    macClaimKFactor μ ν lam ≠ 0 := by
  unfold macClaimKFactor macMono
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ macQ_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ macQ_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ macT_ne_zero))

/-- The integral Macdonald pairing divided by the signed monomial of Claim K. -/
def normalizedMacPair (Q : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  macPair macQ macT Q μ ν lam / macClaimKFactor μ ν lam

/-- Claim K identifies the normalized pairing with the relative cone `K`-polynomial. -/
theorem normalizedMacPair_eq_corrRestrK (hK : UnionMacAll)
    {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size) :
    normalizedMacPair Q μ ν lam = corrRestrK μ ν lam := by
  rw [normalizedMacPair, corrRestrK, if_pos hs,
    div_eq_div_iff (macClaimKFactor_ne_zero μ ν lam)
      (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs)]
  exact (hK Q hQ μ ν lam hs).trans (mul_comm _ _)

/-- The value of `K` after the lattice specialization `ζ` at `u = q`, `v = 1/t`. -/
def macSpecializeKPoly {G : Type*} (K : (G →₀ ℤ) → ℤ)
    (ζ : (G →₀ ℤ) →+ (TBasis →₀ ℤ)) : QQt :=
  MonSymm.specializeKPoly K (fun γ => macQ ^ γ .e1 * macT⁻¹ ^ γ .e2) ζ

/-- For the identity lattice specialization, `macSpecializeKPoly` is ordinary
`kEval` at `u = q` and `v = 1/t`. -/
theorem macSpecializeKPoly_id (K : (TBasis →₀ ℤ) → ℤ) :
    macSpecializeKPoly K (AddMonoidHom.id _) = kEval macQ macT⁻¹ K := by
  unfold macSpecializeKPoly MonSymm.specializeKPoly kEval
  exact finsum_congr fun γ => (mul_assoc (K γ : QQt) _ _).symm

/-- Normalized Macdonald pairings agree for two size-matched triples if their relative cone
classes are obtained from the same model at specializations related by the Weyl action.
There is no partition-shape, frame or chamber hypothesis. -/
theorem normalizedMacPair_eq_of_weyl {σ G W : Type*} [Fintype σ] [Group W]
    (I : Ideal (MvPolynomial σ ℂ)) (weights : σ → G →₀ ℤ)
    (e : W →* MonSymm.monSymm I) (ρ : W →* Multiplicative (AddAut (G →₀ ℤ)))
    (hw : ∀ w m, weights ((e w).val m) = (ρ w).toAdd (weights m))
    (w : W) (ζ : (G →₀ ℤ) →+ (TBasis →₀ ℤ))
    (hK : UnionMacAll) {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam μ' ν' lam' : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (hs' : lam'.size = μ'.size + ν'.size)
    (hmodel : corrRestrK μ ν lam = macSpecializeKPoly (Geo.kPoly weights I) ζ)
    (hmodel' : corrRestrK μ' ν' lam' =
      macSpecializeKPoly (Geo.kPoly weights I) ((MonSymm.specializationAction ρ).smul w ζ)) :
    normalizedMacPair Q μ' ν' lam' = normalizedMacPair Q μ ν lam := by
  rw [normalizedMacPair_eq_corrRestrK hK hQ hs, normalizedMacPair_eq_corrRestrK hK hQ hs',
    hmodel, hmodel']
  exact MonSymm.specialize_kPoly_invariant I weights e ρ hw _ w ζ

/-- Under Claim K for size-matched triples, every chamber of a compatible cone model computes
the normalized Macdonald pairing. Compatibility requires a common grading that contains the
scalings and makes the model ideal homogeneous, and an identification of the specialized
model with the relative cone restriction after removal of the chart tangent-space factor.
No Stanley expansion is assumed. -/
theorem normalizedMacPair_eq_chamber {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F : FrameSums.Frame σ} {I : Ideal (MvPolynomial σ ℂ)}
    (ζ : (Option σ →₀ ℤ) →+ (TBasis →₀ ℤ))
    (hw : FrameSums.ContainsScalings (ζ ∘ FrameSums.frameWt F))
    (hI : Geo.IsHomogeneousIdeal (ζ ∘ FrameSums.frameWt F) I)
    (hK : UnionMacAll) {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size)
    (hmodel : corrRestrK μ ν lam = kEval macQ macT⁻¹ (Geo.kPoly (ζ ∘ FrameSums.frameWt F) I))
    (τ : FrameSums.Chamber F I) :
    normalizedMacPair Q μ ν lam =
      kEval macQ macT⁻¹ (Geo.kPush ζ (FrameSums.frameWt F) τ.ideal) := by
  rw [normalizedMacPair_eq_corrRestrK hK hQ hs, FrameSums.Chamber.kPush_frameWt_eq ζ hw hI, hmodel]

end

end UnionCorr
