import StanleyConj.ShiftedJackMain
import StanleyConj.JackWindow
import StanleyConj.GenKTTSchur

/-!
# A single part of size one in the shift

The multiplicity of the part 1 controls both multiplication by p₁
under Lassalle's shift and its adjoint in the ordinary Jack pairing.
The first calculation gives extra vanishing. It uses no admitted result.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

/-- Appending a part of size one multiplies z by its new multiplicity. -/
theorem zee_one (ρ : PowType) :
    (ρ + Finsupp.single 1 1).zee = ρ.zee * (ρ 1 + 1) := by
  rw [UnionCorr.KTT.zee_sub_single _ 1 (by simp)]
  simp

/-- Appending one part adds one to the length. -/
theorem length_one (ρ : PowType) :
    (ρ + Finsupp.single 1 1).length = ρ.length + 1 := by
  unfold PowType.length
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)]

/-- Multiplication by the first power sum appends a single part. -/
theorem mon_one (ρ : PowType) : (pMon ρ : SymFun K) * p 1 =
    pMon (ρ + Finsupp.single 1 1) := by
  simp [pMon,p,X,monomial_mul]

/-- The Newton recursion in degree one. -/
theorem elem_one : (eFun 1 : SymFun K) = p 1 := by
  rw [eFun_eq one_ne_zero,
    show (antidiagonal (1 : ℕ)).filter (fun a : ℕ × ℕ => a.1 < 1) = {(0,1)} by decide]
  norm_num [eFun_zero,pNat,p]

/-- The evaluation of the shift on one extra power sum p₁ at a node
of size n is multiplied by the difference of n and the old degree. -/
theorem shift_one_mon (P : YoungDiagram → SymFun K) (ρ : PowType) (κ : YoungDiagram) :
    shift P (pMon ρ * p 1) κ = ((κ.size - ρ.size : ℕ) : K) * shift P (pMon ρ) κ := by
  rw [mon_one,shift_pMon,shift_pMon]
  simp only [Pi.smul_apply, smul_eq_mul, characterScale,character,PowType.size_add,
    PowType.size_single, PNat.val_ofNat, mul_one,length_one,zee_one,
    Finsupp.add_apply,Finsupp.single_eq_same]
  by_cases hd : ρ.size+1 ≤ κ.size
  · let r := κ.size - (ρ.size+1)
    have he : κ.size - ρ.size = r+1 := by unfold r; omega
    have hc : ((r+1+ρ 1).choose (ρ 1+1) : K) * ((ρ 1 : K)+1) =
        ((r+1+ρ 1).choose (ρ 1) : K) * ((r : K)+1) := by
      have H := Nat.choose_succ_right_eq (r+1+ρ 1) (ρ 1)
      rw [Nat.add_sub_cancel] at H
      exact_mod_cast H
    have ha : α ≠ 0 := RatFunc.X_ne_zero
    rw [if_pos hd,if_pos (by omega : ρ.size ≤ κ.size),he,← add_assoc]
    simp only [Nat.cast_add,Nat.cast_one,pow_succ]
    have hq : κ.size - (ρ.size + 1) + ρ 1 + 1 = r + 1 + ρ 1 := by unfold r; omega
    rw [hq,add_assoc ρ,← Finsupp.single_add, Nat.add_comm 1 (κ.size - (ρ.size + 1))]
    field_simp
    grind
  · rw [if_neg hd, Nat.sub_eq_zero_of_le (by omega : κ.size ≤ ρ.size)]
    simp

/-- Power-sum expansion with the scalar separated. -/
theorem sum_mon (f : SymFun K) :
    f = ∑ ρ ∈ f.support, coeff ρ f • (pMon ρ : SymFun K) := by
  conv_lhs => rw [f.as_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [pMon,← map_smul,smul_eq_mul,mul_one]

/-- The shifted one-box rule on a homogeneous input. -/
theorem shift_one (P : YoungDiagram → SymFun K) {d : ℕ} {f : SymFun K}
    (hf : SymFun.IsHomogeneous f d) (κ : YoungDiagram) :
    shift P (f * p 1) κ = ((κ.size - d : ℕ) : K) * shift P f κ := by
  rw [sum_mon f, sum_mul, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun ρ hρ => ?_
  rw [smul_mul_assoc,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,shift_one_mon,
    size_of_mem hf hρ,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- Ordinary adjunction, in the scalar product whose weight is z times
alpha to the number of parts. -/
theorem adjoint_one (f g : SymFun K) :
    jackForm α (pderiv 1 f) g * α = jackForm α f (g * p 1) := by
  have hmon (x : SymFun K) (ρ : PowType) :
      jackForm α (pMon ρ) x = coeff ρ x * jackWeight α ρ := by
    simp [jackForm,diagForm,pMon,support_monomial,coeff_monomial]
  rw [sum_mon g,sum_mul]
  simp only [smul_mul_assoc,mon_one,jackForm,diagForm_comm _ (pderiv 1 f),
    diagForm_comm _ f,diagForm_sum_smul_left, sum_mul]
  refine sum_congr rfl fun ρ _ => ?_
  change coeff ρ g * jackForm α (pMon ρ) (pderiv 1 f) * α =
    coeff ρ g * jackForm α (pMon (ρ + Finsupp.single 1 1)) f
  rw [hmon,hmon,SymFun.coeff_pderiv,jackWeight,jackWeight,zee_one,length_one,pow_succ]
  push_cast
  ring

/-- Homogeneity of the integral Jack. -/
theorem homogeneousJ (hP : IsJackP α P) (μ : YoungDiagram) :
    SymFun.IsHomogeneous (J P μ) μ.size := isHomogeneous_smul (hP.homogeneous μ) _

/-- Extra vanishing of the integral shifted Jack on shapes not containing μ.
The one-box recurrence increases the first input while preserving noncontainment. -/
theorem extra (hP : IsJackP α P) (hn : ¬ μ ≤ lam) : shiftedJ P μ lam = 0 := by
  generalize he : lam.size - μ.size = d
  induction d generalizing μ with
  | zero =>
    rcases lt_or_eq_of_le (show lam.size ≤ μ.size by omega) with hl|hl
    · exact shift_below P (homogeneousJ hP μ) hl
    rw [shiftedJ_on_size hP hl, if_neg (fun e => hn e.le)]
  | succ d ih =>
    have hz : shift P (J P μ * p 1) lam = 0 := by
      rw [← elem_one,jackJ,smul_mul_assoc,
        knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP μ 1 le_rfl,
        map_smul,map_sum,Pi.smul_apply,Finset.sum_apply]
      suffices (∑ x ∈ vStrips μ 1, shift P
          (jackVPieriCoeff α μ x • P x) lam) = 0 by rw [this,smul_zero]
      apply sum_eq_zero
      intro ρ hρ
      obtain ⟨hs,hsub,_⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hρ
      have hx := ih (μ := ρ) (fun hh => hn (hsub.trans hh)) (by omega)
      rw [shiftedJ,jackJ,map_smul,Pi.smul_apply,smul_eq_mul] at hx
      rw [map_smul,Pi.smul_apply,(mul_eq_zero.mp hx).resolve_left (jackC_ne_zero ρ),smul_zero]
    rw [shift_one P (homogeneousJ hP μ),he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

/-- Extraction at λ only uses values on its subdiagrams. -/
theorem project_of_zero_below (hP : IsJackP α P) {F : YoungDiagram → K}
    (hz : ∀ ρ, ρ ≤ lam → F ρ = 0) : project P lam F = 0 := by
  have H (n : ℕ) : ∀ ρ, ρ ≤ lam → residual P n F ρ = 0 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      intro ρ hρ
      rw [residual, LinearMap.comp_apply,LinearMap.sub_apply, LinearMap.id_apply,
        Pi.sub_apply,ih ρ hρ,layer,LinearMap.sum_apply,Finset.sum_apply]
      suffices ∀ κ : YoungDiagram, residual P n F κ = 0 ∨ shiftedJ P κ ρ = 0 by
        rw [sum_eq_zero,sub_zero]
        intro κ _
        rcases this κ with h|h <;> simp [h]
      intro κ
      by_cases hk : κ ≤ ρ
      · exact Or.inl (ih _ (hk.trans hρ))
      exact Or.inr (extra hP hk)
  simp [project,H _ _ le_rfl]

end ShiftedJack
