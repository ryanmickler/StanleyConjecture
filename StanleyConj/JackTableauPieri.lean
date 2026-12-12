import StanleyConj.JackTableauSupport
import StanleyConj.JackStanleyPieriProof
import StanleyConj.PieriInduction

/-!
# A vertical Pieri criterion for the Jack tableau formula

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 5.1, p. 13, identifies
the symmetric tableau sum with `J`. Here we give a separate characterization of the partition
coefficient identity by the vertical Pieri rule. We use the Jack rule already proved in
`JackStanleyPieriProof` and uniqueness by induction on degree and dominance.
-/

noncomputable section
open scoped Classical
open Finset YoungDiagram
namespace SymFun.KnopSahi

local notation "K" => RatFunc ℚ

/-- Sum the Knop–Sahi weights over tableaux of each partition content and
attach the corresponding monomial symmetric function in degree `|λ|`. -/
def tableauJ (lam : YoungDiagram) : SymFun K :=
  ∑ μ ∈ partitionsOf lam.size,
    Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) • monomialSF μ

/-- Dividing the tableau sum by the product of the lower hooks puts it in the
normalization of the monic Jack family. -/
def tableauP (lam : YoungDiagram) : SymFun K := (jackC jackAlpha lam)⁻¹ • tableauJ lam

/-- In degree `|λ|`, the coefficient of `m_μ` in the tableau sum is the
weight of the tableaux of content `μ`, summed over that content. -/
theorem monCoeff_tableauJ {lam μ : YoungDiagram} (hs : μ.size = lam.size) :
    monCoeff lam.size μ (tableauJ lam) =
      Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) := by
  classical
  rw [tableauJ, monCoeff_sum, sum_eq_single_of_mem μ (PairForm.mem_partitionsOf.mpr hs)]
  · rw [monCoeff_smul, monCoeff_monomialSF_self hs, mul_one]
  · intro ν hν hne
    rw [monCoeff_smul, monCoeff_monomialSF_of_ne (PairForm.mem_partitionsOf.mp hν)
      (hs ▸ μ.length_le_size) hne.symm, mul_zero]

/-- Equality at every partition content of the correct size identifies the
normalized tableau sum with the monic Jack function of the given shape. -/
private theorem tableauP_eq_iff {P : YoungDiagram → SymFun K} (hP : IsJackP jackAlpha P)
    (lam : YoungDiagram) :
    tableauP lam = P lam ↔ ∀ μ : YoungDiagram, μ.size = lam.size →
      monCoeff lam.size μ (jackJ jackAlpha P lam) =
        Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) := by
  have hc := jackC_alpha_ne_zero lam
  have hnorm : tableauP lam = P lam ↔ tableauJ lam = jackJ jackAlpha P lam := by
    constructor
    · intro h
      rw [jackJ, ← h, tableauP, smul_inv_smul₀ hc]
    · intro h
      rw [tableauP, h, jackJ, inv_smul_smul₀ hc]
  rw [hnorm]
  constructor
  · intro h μ hs
    rw [← h, monCoeff_tableauJ hs]
  · intro h
    apply sub_eq_zero.mp
    have hd : IsHomogeneous (tableauJ lam - jackJ jackAlpha P lam) lam.size :=
      (MvPolynomial.weightedHomogeneousSubmodule K (fun i : ℕ+ => (i : ℕ)) lam.size).sub_mem
        (isHomogeneous_sum_smul_monomialSF _ _ (fun _ hs => PairForm.mem_partitionsOf.mp hs))
        (isHomogeneous_smul (hP.homogeneous lam) _)
    apply eq_zero_of_monCoeff hd
    intro μ hμ
    by_contra hn
    have hs := size_eq_of_monCoeff_ne_zero hd hμ hn
    exact hn (by rw [monCoeff_sub, h μ hs, monCoeff_tableauJ hs, sub_self])

/-- At the empty partition the normalized tableau sum agrees with any Jack family. This is the
height-zero case of `tableau_coeff_column` after dividing by the lower hook product. -/
private theorem tableauP_bot {P : YoungDiagram → SymFun K} (hP : IsJackP jackAlpha P) :
    tableauP ⊥ = P ⊥ := by
  have hb := eq_rect_one_of_rowLen_zero_le_one (μ := ⊥) (by rw [MacPieri.rowLen_bot]; decide)
  apply (tableauP_eq_iff hP _).mpr
  rw [hb]
  exact tableau_coeff_column hP _

/-- A family `Q` agreeing at the empty partition with a Jack family `P` and satisfying the
Jack vertical Pieri rule for every `r ≥ 1` equals `P`. The leading term has nonzero
coefficient, so induction on degree and dominance determines it from the remaining terms. -/
theorem eq_jack_of_vertical_pieri {P Q : YoungDiagram → SymFun K}
    (hP : IsJackP jackAlpha P) (hbot : Q ⊥ = P ⊥)
    (hQ : ∀ σ r, 1 ≤ r → Q σ * eFun r =
      ∑ lam ∈ vStrips σ r, jackVPieriCoeff jackAlpha σ lam • Q lam) : Q = P := by
  classical
  funext μ
  refine verticalPieri_induction (fun τ => Q τ = P τ) hbot ?_ μ
  intro σ r d hr hrn _ hsz hbase hother
  let I₀ := initSeg d r
  have hI₀ : I₀ ∈ MacPieri.strips d r σ :=
    MacPieri.mem_strips.mpr ⟨card_initSeg hrn, MacPieri.anti_initSeg σ r⟩
  let c (I : Finset (Fin d)) := jackVPieriCoeff jackAlpha σ (PairForm.addStrip σ I)
  have hsum : ∑ I ∈ MacPieri.strips d r σ, c I • Q (PairForm.addStrip σ I) =
      ∑ I ∈ MacPieri.strips d r σ, c I • P (PairForm.addStrip σ I) := by
    calc
      _ = Q σ * eFun r := (sum_vStrips_by_rows σ r d hsz _).symm.trans (hQ σ r hr).symm
      _ = P σ * eFun r := by rw [hbase]
      _ = _ := (knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP σ r hr).trans
        (sum_vStrips_by_rows σ r d hsz _)
  have hrest : ∀ I ∈ (MacPieri.strips d r σ).erase I₀,
      c I • Q (PairForm.addStrip σ I) = c I • P (PairForm.addStrip σ I) := by
    intro I hI
    rw [hother I hI]
  rw [← add_sum_erase _ _ hI₀, ← add_sum_erase _ _ hI₀, sum_congr rfl hrest] at hsum
  have htop := add_right_cancel hsum
  have hc : c I₀ ≠ 0 := prod_ne_zero_iff.mpr fun s _ =>
    div_ne_zero (JackLimit.jackBox_ne_zero _ s) (JackLimit.jackBox_ne_zero _ s)
  exact (smul_right_injective _ hc) htop

/-- For `IsJackP jackAlpha P`, the coefficient identity of Knop–Sahi Theorem 5.1 for all
partition pairs of equal size is equivalent to the Jack vertical Pieri rule for `tableauP` at
all positive strip sizes. The forward direction transports the Jack rule. The converse uses
the empty tableau and `eq_jack_of_vertical_pieri`. -/
theorem tableau_formula_iff_vertical_pieri {P : YoungDiagram → SymFun K}
    (hP : IsJackP jackAlpha P) :
    (∀ lam μ : YoungDiagram, μ.size = lam.size → monCoeff lam.size μ (jackJ jackAlpha P lam) =
      Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val)) ↔
    ∀ σ r, 1 ≤ r → tableauP σ * eFun r =
      ∑ lam ∈ vStrips σ r, jackVPieriCoeff jackAlpha σ lam • tableauP lam := by
  constructor
  · intro h
    have he : tableauP = P := funext fun lam => (tableauP_eq_iff hP lam).mpr (h lam)
    rw [he]
    exact knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP
  · intro h lam
    exact (tableauP_eq_iff hP lam).mp (congrFun (eq_jack_of_vertical_pieri hP (tableauP_bot hP) h) lam)

end SymFun.KnopSahi
