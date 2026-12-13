import StanleyConj.ShiftedJackInterpolation
import StanleyConj.GeoJackPoly

/-!
# Top degree of the shifted Jack product

A normalization check for the two integrality results. The family defined by the
character expansion recovers the ordinary norm-cleared Jack pairing in top degree.
-/

open SymFun MvPolynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha

/-- The component at the sum of two degree bounds multiplies the corresponding
components, also when one of the bounds is strict. -/
theorem top_mul {N a b : ℕ} {f g : NodePoly N}
    (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    homogeneousComponent (a + b) (f * g) =
      homogeneousComponent a f * homogeneousComponent b g := by
  have hd := totalDegree_mul f g
  rcases hf.eq_or_lt with h | h
  · rcases hg.eq_or_lt with h' | h'
    · rw [← h, ← h', Geo.JackPoly.homogeneousComponent_mul_top]
    · rw [homogeneousComponent_eq_zero _ _ (by omega : (f * g).totalDegree < a + b),
        homogeneousComponent_eq_zero _ _ h', mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega : (f * g).totalDegree < a + b),
      homogeneousComponent_eq_zero _ _ h, zero_mul]

variable {N : ℕ} {lam : YoungDiagram} {P : YoungDiagram → SymFun K}

/-- A symmetric polynomial supported in degrees below the output size
has zero projection. This version only needs the field-valued shift theorem. -/
theorem project_below (hP : IsJackP α P) (hshift : HasShiftPolynomial P)
    (hn : 0 < N) (hl : lam.size ≤ N)
    (d : ℕ) (hbound : d ≤ lam.size) {F : YoungDiagram → K} {g : NodePoly N}
    (hg : g.IsSymmetric) (hd : ∀ m ∈ g.support, Finsupp.degree m < d)
    (hv : ∀ κ : YoungDiagram, κ.size ≤ lam.size → eval (node N κ) g = F κ) :
    project P lam F = 0 := by
  induction d generalizing F g with
  | zero =>
    have hzero : g = 0 := by
      ext m
      by_contra hne
      rw [coeff_zero] at hne
      exact Nat.not_lt_zero _ (hd m (mem_support_iff.mpr hne))
    exact project_zero P fun κ hk => by rw [← hv κ hk,hzero,map_zero]
  | succ d ih =>
    have ht := KnopTopPart.isSymmetric_homogeneousComponent hg d
    obtain ⟨f, hf, he⟩ := exists_homogeneous_toPoly_eq ht
      (homogeneousComponent_isHomogeneous d g)
    obtain ⟨q,hs,hq,heq,hv'⟩ :=
      hshift N d hn (by omega) f hf
    have hr := ih (by omega) (F := F - shift P f) (hg.sub hs)
      (support_sub_lift hd hq (heq.trans he)) (fun κ hk => by
        rw [map_sub,hv κ hk,hv' κ (κ.length_le_size.trans (hk.trans hl)), Pi.sub_apply])
    rwa [map_sub, project_shift hP lam hf, if_neg (by omega), sub_zero] at hr

/-- Projecting a degree-bounded polynomial at the top degree gives the
ordinary scalar product with the output integral Jack. -/
theorem project_leading (hP : IsJackP α P) (hshift : HasShiftPolynomial P)
    (hn : 0 < N) (hl : lam.size ≤ N)
    {F : NodePoly N} {f : SymFun K} (hs : F.IsSymmetric) (hd : F.totalDegree ≤ lam.size)
    (hf : SymFun.IsHomogeneous f lam.size) (he : homogeneousComponent lam.size F = toPoly N f) :
    project P lam (fun κ => eval (node N κ) F) = jackForm α f (jackJ α P lam) := by
  obtain ⟨q,hq,hqd,hqt,hqv⟩ :=
    hshift N lam.size hn hl f hf
  have H := project_below hP hshift hn hl lam.size le_rfl
    (F := (fun κ => eval (node N κ) F) - shift P f) (hs.sub hq)
    (support_sub_lift (fun m hm => Nat.lt_succ_of_le ((le_totalDegree hm).trans hd))
      hqd (hqt.trans he.symm)) (fun κ hk => by
        rw [map_sub,hqv κ (κ.length_le_size.trans (hk.trans hl))]; rfl)
  rwa [map_sub,sub_eq_zero,project_shift hP lam hf,if_pos rfl,shift_on_size P hf,
    mul_div_cancel₀ _ (pow_ne_zero _ (show α ≠ 0 from RatFunc.X_ne_zero))] at H

/-- The field-valued shift alone gives the support bound and the ordinary
pairing in top degree. Project the product of the two interpolation
polynomials, using its highest component in the equality case. -/
theorem pairing_of_shift (hP : IsJackP α P) (hs : HasShiftPolynomial P)
    {μ ν : YoungDiagram} (he : μ.size + ν.size ≤ lam.size) :
    pairing P μ ν lam =
      if μ.size + ν.size = lam.size then jackPair α P μ ν lam else 0 := by
  let N := lam.size + 1
  have hn : 0 < N := Nat.succ_pos _
  have hl : lam.size ≤ N := Nat.le_succ _
  have hj (σ : YoungDiagram) : SymFun.IsHomogeneous (jackJ α P σ) σ.size :=
    isHomogeneous_smul (hP.homogeneous σ) _
  obtain ⟨f,hf,hfd,hft,hfv⟩ := hs N _ hn (by omega) _ (hj μ)
  obtain ⟨g,hg,hgd,hgt,hgv⟩ := hs N _ hn (by omega) _ (hj ν)
  have hd := (totalDegree_mul f g).trans (Nat.add_le_add hfd hgd)
  have hv (κ : YoungDiagram) (hk : κ.size ≤ lam.size) :
      eval (node N κ) (f*g) = (shiftedJ P μ * shiftedJ P ν) κ := by
    have hlen := κ.length_le_size.trans (hk.trans hl)
    rw [map_mul,hfv κ hlen,hgv κ hlen]
    rfl
  unfold pairing
  split
  · rename_i h
    have heq := project_zero P (lam := lam)
      (F := shiftedJ P μ * shiftedJ P ν - fun κ => eval (node N κ) (f*g))
      (fun κ hk => by rw [Pi.sub_apply,hv κ hk,sub_self])
    rw [map_sub,sub_eq_zero] at heq
    rw [heq]
    apply project_leading hP hs hn hl (f := jackJ α P μ * jackJ α P ν) (hf.mul hg) (hd.trans he)
    · rw [← h]
      exact IsWeightedHomogeneous.mul (hj μ) (hj ν)
    · rw [← h,top_mul hfd hgd,hft,hgt,map_mul]
  · rename_i h
    exact project_below hP hs hn hl _ le_rfl (hf.mul hg)
      (fun _ hm => (le_totalDegree hm).trans_lt (hd.trans_lt (lt_of_le_of_ne he h))) hv

/-- In degree `|μ| + |ν|` the shifted pairing equals the ordinary Jack
pairing. This retains the interpolation interface for callers using the
bar operator. The field-valued shift suffices by `pairing_of_shift`. -/
theorem pairing_top_of_interpolation {P : YoungDiagram → SymFun K} (hP : IsJackP α P)
    (hs : HasShiftPolynomial P) (hb : HasBarOperator) {μ ν lam : YoungDiagram}
    (he : μ.size + ν.size = lam.size) :
    pairing P μ ν lam = jackPair α P μ ν lam := by
  have _ := hb
  rw [pairing_of_shift hP hs he.le, if_pos he]

end ShiftedJack
