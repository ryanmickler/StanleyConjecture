import StanleyConj.HookRibbonScaledLowest
import StanleyConj.SmoothHornInduction
import StanleyConj.StanleySmoothFinal

/-!
# Scaled dilation at multiplicity one

This proves the smooth case of equations (1) and (2) of
`notes/hook_family/scaled_dilation.md` at `da87d9f` for **any** second
partition. The linear presentation comes from the Lagrangian tangent
cone. Its lower normals are the complement of the upper assignment,
so weight zero of the Stanley diagram counts them. No matrix section
is taken at a smooth point.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset Characters Geo UnionCorr UnionCorr.StairTC StanleySum
open UnionCorr.StanleySmooth UnionCorr.StanleySmooth.MacAux

variable {μ ν lam : YoungDiagram} {σ : Type} [Fintype σ] {p : ℕ}

/-- The linear equation for each of the three diagrams' boxes. Its
degree one in the dilation parameter is included by `linear`. -/
def smoothWeight (A : Finset (Box μ ν lam)) (i : Box μ ν lam) : Weight :=
  if i ∈ A then boxU i else -boxL i

/-- The normal with inverse character occurs precisely off the upper set. -/
theorem low_smoothWeight (A : Finset (Box μ ν lam)) (i : Box μ ν lam) :
    low (smoothWeight A i) ↔ i ∉ A := by
  by_cases hi : i ∈ A <;> simp [smoothWeight, hi, low, boxU, boxL, wt2_e2]
  omega

/-- Each smooth weight has one of the two required orientations. -/
theorem smooth_sign (A : Finset (Box μ ν lam)) (i : Box μ ν lam) :
    NormalSign (smoothWeight A i) := by
  by_cases hi : i ∈ A <;>
    simp [NormalSign, smoothWeight, hi, boxU, boxL, wt2_e1, wt2_e2]
  omega

/-- Equation (2) on the original linear cone, with no cut or matrix factor. -/
def smoothCoefficient (D : Axes σ p) (A : Finset (Box μ ν lam)) : Rat σ :=
  external D lam.size (armSum μ + armSum ν) (legSum lam + lam.size) (smoothWeight A)

/-- Forgetting dilation recovers the Euler product in the original grading. -/
theorem smooth_factors (p : ℕ) (A : Finset (Box μ ν lam)) :
    (∏ i, (1 - laurent (linear (smoothWeight A i) ∘ (plane p).dir))) =
    ((normalWts A).map fun γ => 1 - macQ ^ γ .e1 * (macT⁻¹) ^ γ .e2).prod := by
  have he (w : Weight) : laurent (linear w ∘ (plane p).dir) =
      macQ ^ addDeg w .e1 * (macT⁻¹) ^ addDeg w .e2 := by
    rw [laurent, Fin.prod_univ_two]
    change macQ ^ w .e1 * macT ^ (-w .e2) = _
    simp [addDeg, zpow_neg]
  rw [prod_map_normalWts, ← prod_mul_prod_compl A]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [smoothWeight, ite_eq_left hi, he]
  · refine prod_congr rfl fun i hi => ?_
    rw [smoothWeight, ite_eq_right (mem_compl.mp hi), he]

/-- Claim K identifies the plane restriction of the smooth product with
the Macdonald coefficient, for any linear presentation at multiplicity one. -/
theorem smooth_physical (p : ℕ) {Q : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) (hc : lrCoeff μ ν lam = 1)
    {A : Finset (Box μ ν lam)} (hL : KTCLinear μ ν lam A) :
    smoothCoefficient (plane p) A = macPair macQ macT Q μ ν lam := by
  have hs := (lrCoeff_eq_one_size hc).symm
  have hon := Horn.onUnion_of_one hc
  have he := unionMac Q hQ μ ν lam hs hon
  unfold KTCLinear at hL
  rw [hL, kEval_altSumM _ _ macQ_ne_zero (inv_ne_zero macT_ne_zero) _ _ (kTS_finite _ _ _),
    ← mul_assoc, macMono_eq] at he
  apply mul_right_cancel₀ (kEval_kTS_ne_zero μ ν lam)
  rw [he, smoothCoefficient, external, smooth_factors, laurent, Fin.prod_univ_two]
  change (-1 : QQt)^lam.size *
    (macQ ^ ((armSum μ + armSum ν : ℕ) : ℤ) *
      macT ^ ((legSum lam + lam.size : ℕ) : ℤ)) * _ * _ = _
  rw [zpow_natCast, zpow_natCast]

/-- Weight zero of the Stanley diagram gives precisely `N` lower normals.
This count applies to the uncut tangent cone. -/
theorem smooth_lower (hc : lrCoeff μ ν lam = 1)
    {A : Finset (Box μ ν lam)} (hL : KTCLinear μ ν lam A) :
    lower (smoothWeight A) = lam.size := by
  obtain ⟨Q,hQ,_⟩ := macdonald1995_vi_eq_4_7_exists_unique
  have hs := (lrCoeff_eq_one_size hc).symm
  have hon := Horn.onUnion_of_one hc
  have hK := claimKWeakAt_of_unionMac unionMac Q hQ μ ν lam hs hon
  have hw := (macPair_eq_value_and_weight_zero_of_ktcLinear macAtZero Q hQ μ ν lam A hc hL hK).1
  rw [dictWeight] at hw
  have h : univ.filter (fun i => low (smoothWeight A i)) = Aᶜ := by
    ext i
    simp [low_smoothWeight]
  rw [lower, h]
  omega

/-- A single smooth product has no exterior shift on the plane. This
uses the constant term of the Macdonald coefficient to fix both powers. -/
theorem smooth_plane_zero (p : ℕ) (hc : lrCoeff μ ν lam = 1)
    {A : Finset (Box μ ν lam)} (hL : KTCLinear μ ν lam A) :
    outside (smoothWeight A) (armSum μ + armSum ν) (legSum lam + lam.size) ∘
      (plane p).dir = 0 := by
  obtain ⟨Q,hQ,_⟩ := macdonald1995_vi_eq_4_7_exists_unique
  let z := outside (smoothWeight A) (armSum μ + armSum ν) (legSum lam + lam.size) ∘
    (plane p).dir
  have hres := MacZero.hasRes_macPair hQ μ ν lam
  rw [hc] at hres
  obtain ⟨_,_,h⟩ := plane_minimum (lam.size + lower (smoothWeight A))
    (fun _ : Unit => z) (fun i => normal (plane p) (smoothWeight A i))
    (fun _ => univ) (fun i => normal_ne _ (smooth_sign A i))
    (G := macPair macQ macT Q μ ν lam) (by
      rw [← smooth_physical p hQ hc hL, smoothCoefficient, external_eq _ _ _ _ (smooth_sign A)]
      simp [z, mul_assoc]) (macPair_is_polynomial hQ _ _ _) hres zero_lt_one
  change z = 0
  by_contra hn
  simp [atOrigin, hn] at h

/-- Each oriented linear character contains at least one plane variable,
also when the extra variables are independent. -/
theorem smooth_site (D : Axes σ p) (A : Finset (Box μ ν lam)) (i : Box μ ν lam) :
    normal D (smoothWeight A i) D.q ≠ 0 ∨ normal D (smoothWeight A i) D.s ≠ 0 := by
  by_contra! h
  have he := smooth_sign A i
  have hq := normal_apply D he D.q
  have hs := normal_apply D he D.s
  rw [h.1, D.hq] at hq
  rw [h.2, D.hs] at hs
  by_cases hl : low (smoothWeight A i) <;> simp [hl, linear] at hq hs <;>
    rcases he with he | he <;> omega

/-- The smooth Laurent unit consists of the dilation power alone. -/
def smoothUnit (N : ℕ) : Dir p → ℤ
  | .u => N
  | _ => 0

/-- Stronger positivity for the uncut cone with any choice of axes.
The matrix ratios act trivially in this linear presentation. -/
theorem smooth_axes (D : Axes σ p) (hc : lrCoeff μ ν lam = 1)
    {A : Finset (Box μ ν lam)} (hL : KTCLinear μ ν lam A) :
    Strong D lam.size 1 (smoothCoefficient D A / laurent (smoothUnit lam.size ∘ D.dir)) := by
  let f : Dir p → ℤ :=
    outside (smoothWeight A) (armSum μ + armSum ν) (legSum lam + lam.size)
  have hz := smooth_plane_zero p hc hL
  have hq : f .q = 0 := congrFun hz 0
  have hs : f .s = 0 := congrFun hz 1
  have hu : f .u = lam.size := by
    unfold f at hs ⊢
    rw [outside_u, hs, zero_add, smooth_lower hc hL]
  have hf : smoothUnit lam.size = f := by
    funext j
    cases j with
    | q => exact hq.symm
    | s => exact hs.symm
    | u => exact hu.symm
    | ratio v => exact (outside_ratio _ _ _ _).symm
  refine strong_of_sum _ _ _ _ (fun _ : Unit => 0)
    (fun i => normal D (smoothWeight A i)) (fun _ => univ) univ
    (by simp) ?_ (by simp) (by simp) (smooth_site _ A) ?_
  · intro k
    have hsize := lrCoeff_eq_one_size hc
    simp only [card_univ, Box, Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] at *
    omega
  · rw [smoothCoefficient, external_eq _ _ _ _ (smooth_sign A), smooth_lower hc hL,
      (show Even (lam.size+lam.size) from ⟨_, rfl⟩).neg_one_pow, one_mul,
      hf]
    have hn : laurent (f ∘ D.dir) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (indet_ne_zero j)
    rw [mul_div_cancel_left₀ _ hn]
    simp

/-- The original cone at multiplicity one has lowest power `N`. The
normalized coefficient has a nonnegative mixed expansion of order `2N`
and specializes to 1 at the origin of the two plane coordinates. -/
theorem smooth_strong (p : ℕ) (hc : lrCoeff μ ν lam = 1)
    {A : Finset (Box μ ν lam)} (hL : KTCLinear μ ν lam A) :
    Strong (scaled p) lam.size 1
      (smoothCoefficient (scaled p) A / indet (2 : Fin 3) ^ lam.size) := by
  rw [← scaled_unit _ (smoothUnit (p := p) lam.size) rfl rfl rfl]
  exact smooth_axes _ hc hL

/-- Existence of the original linear presentation in the preceding theorem,
for arbitrary partitions with Littlewood–Richardson coefficient one. -/
theorem exists_linear (hc : lrCoeff μ ν lam = 1) :
    ∃ A, KTCLinear μ ν lam A :=
  ktcLinear_of_lagrangian (lrCoeff_eq_one_size hc).symm (Horn.smoothAtDim_of_one hc)

end SymFun.HookRibbon.Scaled
