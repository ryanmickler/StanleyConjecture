import StanleyConj.ShiftedCutPieri

/-!
# Transfer of an ordinary pairing across a common corner

The vertical Pieri induction in JackWindow works on any family of input
diagrams. Here the family consists of subdiagrams of λ admitting the
same removable corner as λ. Removing it identifies the two strip sums.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

open YoungDiagram SymFun.Jack613Aux
variable {ρ τ : YoungDiagram} {b : ℕ × ℕ} {t j k : ℕ}

open JackWindow

/-- The factor by which restoring the corner changes the row quotient. -/
def correction (b : ℕ × ℕ) (μ : YoungDiagram) : K :=
  rowProd b μ / rowProd b (cutAt b μ)

/-- The correction is a quotient of nonzero hook ratios. -/
theorem corr_ne (b : ℕ × ℕ) (μ : YoungDiagram) : correction b μ ≠ 0 :=
  div_ne_zero (row_ne _ _) (row_ne _ _)

/-- The row correction gives the change in each individual strip. -/
theorem step_correction (m : Corner μ b) (r : Corner ρ b) (h : μ ≤ ρ) :
    jackVPieriCoeff α μ ρ * correction b μ =
      jackVPieriCoeff α (cutAt b μ) (cutAt b ρ) * correction b ρ := by
  have he := pieri_cut m.cut r.cut h
  unfold correction
  field_simp [row_ne] at he ⊢
  linear_combination he

/-- A common corner can be removed from one input and the output.
The monic coefficients differ only by the endpoint corrections. -/
theorem monic_cut (hP : IsJackP α P) (m : Corner μ b) (l : Corner lam b)
    (ν : YoungDiagram) :
    monic P μ ν lam * correction b μ =
      monic P (cutAt b μ) ν (cutAt b lam) * correction b lam := by
  by_cases hle : μ ≤ lam
  · refine pieri_ext (fun ρ => ρ ≤ lam ∧ Corner ρ b)
      (fun ρ τ => monic P ρ τ lam * correction b ρ)
      (fun ρ τ => monic P (cutAt b ρ) τ (cutAt b lam) * correction b lam)
      ?_ ?_ ν μ ⟨hle,m⟩
    · rintro ρ ⟨hr,hc⟩
      rw [monic_bot hP, monic_bot hP]
      by_cases he : ρ = lam
      · subst ρ; simp
      rw [if_neg he,if_neg (fun hx => he (hc.cut.ext l.cut hx)),zero_mul,zero_mul]
    · rintro σ k hk ih δ ⟨hd,hc⟩
      rw [transfer_inside hP _ _ _ hk,transfer_inside hP _ _ _ hk]
      have sub {ρ : YoungDiagram} (hr : ρ ∈ (vStrips δ k).filter (fun ρ => ρ ≤ lam)) :
          δ ≤ ρ ∧ ρ ≤ lam ∧ Corner ρ b := by
        obtain ⟨hv,hρ⟩ := mem_filter.mp hr
        have hδ := ((SchurFacts.mem_vStrips_iff _ _ _).mp hv).2.1
        exact ⟨hδ,hρ,corner_between hc l hδ hρ⟩
      refine sum_bij (fun ρ _ => cutAt b ρ) ?_ ?_ ?_ ?_
      · intro ρ hr
        obtain ⟨_,hρ,hc'⟩ := sub hr
        exact mem_filter.mpr ⟨(strip_cut hc.cut hc'.cut).mp (mem_filter.mp hr).1,
          (hc'.cut.le_iff l.cut).mp hρ⟩
      · intro ρ hr τ ht he
        exact (sub hr).2.2.cut.ext (sub ht).2.2.cut he
      · intro τ ht
        obtain ⟨hv,ht'⟩ := mem_filter.mp ht
        obtain ⟨ρ,hρ,_,hs⟩ := lift_interval hc.cut l.cut
          ((SchurFacts.mem_vStrips_iff _ _ _).mp hv).2.1 ht'
        exact ⟨ρ,mem_filter.mpr ⟨(strip_cut hc.cut hρ).mpr hv,hs⟩,hρ.eq⟩
      · intro ρ hr
        obtain ⟨hδ,hρ,hc'⟩ := sub hr
        have hp := step_correction hc hc' hδ
        have hi := ih ρ ⟨hρ,hc'⟩
        rw [mul_right_comm,hp,mul_right_comm,mul_assoc,hi,mul_assoc]
  · rw [monic_zero hP hle,monic_zero hP (mt (m.cut.le_iff l.cut).mpr hle),zero_mul,zero_mul]

/-- Conversion to the integral pairing. -/
theorem pair_monic (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) :
    jackPair α P μ ν lam =
      monic P μ ν lam * jackC α μ * jackC α ν * jackCU α lam := by
  have h := JackWindow.upper_ne lam
  simp only [jackPair,jackJ,monic,jackForm]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,diagForm_smul_right,
    diagForm_comm,diagForm_smul_right,diagForm_comm]
  field_simp

/-- Multiplier for restoring a box to an input. -/
def inputRatio (b : ℕ × ℕ) (μ η : YoungDiagram) :=
  jackC α μ / jackC α η / correction b μ

/-- Multiplier for restoring a box to the output. This includes the
upper hook of the new corner itself. -/
def outputRatio (b : ℕ × ℕ) (μ η : YoungDiagram) :=
  jackCU α μ / jackCU α η * correction b μ

/-- The integral pairing changes by the input and output ratios. -/
theorem pair_cut (hP : IsJackP α P) (n : Cut ν β b) (l : Cut lam γ b) (η : YoungDiagram) :
    jackPair α P η ν lam =
      inputRatio b ν β * outputRatio b lam γ * jackPair α P η β γ := by
  have he := monic_cut hP n.corner l.corner η
  rw [n.eq,l.eq] at he
  have hs (σ τ : YoungDiagram) : jackPair α P η σ τ = jackPair α P σ η τ := by
    unfold jackPair; rw [mul_comm]
  rw [hs,hs β,pair_monic,pair_monic,inputRatio,outputRatio,
    (eq_div_iff (corr_ne b ν)).mpr he]
  field_simp [corr_ne,jackC_ne_zero,JackWindow.upper_ne]

end ShiftedJack
