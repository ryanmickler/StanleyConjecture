import StanleyConj.HookRibbonInitialDistanceIdeal

/-!
# Signed displacement components on the circular complex

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). Shift signed
displacements by twice the matrix size to take natural weight components
in an ordinary degree. Scalar multiplication and physical diagonal
conjugation preserve the rank and square-zero equations.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p a b : ℕ} {pos : Bool} {f : MvPolynomial (NCoord (a+b+1)) ℂ}

/-- Source and target in the physical indexing, exchanged for the
opposite sign of displacement. -/
def orientedEnds (pos : Bool) (c : NCoord p) : ℕ × ℕ :=
  if pos then arrowEnds c else (arrowEnds c).swap

/-- Displacement in the chosen orientation, shifted to be nonnegative. -/
def orientedGrade (pos : Bool) (c : NCoord p) :=
  2*p + (orientedEnds pos c).2 - (orientedEnds pos c).1

/-- The shift is large enough for every physical endpoint. -/
theorem orientedGrade_add (pos : Bool) (c : NCoord p) :
    orientedGrade pos c + (orientedEnds pos c).1 = 2*p + (orientedEnds pos c).2 := by
  unfold orientedGrade
  apply Nat.sub_add_cancel
  cases pos <;> cases c <;> simp only [orientedEnds,arrowEnds,Prod.fst_swap,Prod.snd_swap,
    Bool.false_eq_true,↓reduceIte] <;> omega

/-- The shifted weight of a monomial encodes its signed length
when ordinary degree is fixed. -/
theorem orientedGrade_weight (pos : Bool) (d : NCoord p →₀ ℕ) :
    (Finsupp.weight (orientedGrade pos) d : ℤ) =
      (2*p : ℕ) * (d.degree : ℤ) + signedLength pos d := by
  rw [Finsupp.weight_eq_sum,Finsupp.degree_eq_sum,signedLength,Finsupp.weight_eq_sum,
    Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have h : (orientedGrade pos c : ℤ) = (↑(2*p : ℕ) : ℤ) + signedStep pos c := by
    have he := arrowEnds_sub c
    have hg := orientedGrade_add pos c
    cases pos <;> cases hs : sitePos (coordSite c) <;>
      simp only [orientedEnds,signedStep,hs,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,Prod.fst_swap,
        Prod.snd_swap] at he hg ⊢ <;> omega
  simp only [nsmul_eq_mul,Nat.cast_id,Nat.cast_mul,h]
  ring

/-- Multiplication by the shifted grade is a diagonal conjugation
followed by uniform scalar dilation. -/
theorem orientedGrade_scale (pos : Bool) {x : NCoord (a+b+1) → ℂ}
    (hx : x ∈ Zset a b) {z : ℂ} (hz : z ≠ 0) :
    (fun c => z ^ orientedGrade pos c * x c) ∈ Zset a b := by
  let u := Units.mk0 z hz
  let v (i : ℕ) := if pos then u^i else (u^i)⁻¹
  convert Zset_scale (vertexScale_mem v hx) (pow_ne_zero (2*(a+b+1)) hz) using 1
  funext c
  have he : v (arrowEnds c).2 / v (arrowEnds c).1 =
      u ^ (orientedEnds pos c).2 / u ^ (orientedEnds pos c).1 := by
    cases pos <;> simp [v,orientedEnds,div_eq_mul_inv,mul_comm]
  rw [vertexScale,he,← mul_assoc]
  congr 1
  change z ^ orientedGrade pos c = z ^ (2*(a+b+1)) *
    ((u ^ (orientedEnds pos c).2 / u ^ (orientedEnds pos c).1 : ℂˣ) : ℂ)
  have hu : u ^ orientedGrade pos c = u ^ (2*(a+b+1)) *
      (u ^ (orientedEnds pos c).2 / u ^ (orientedEnds pos c).1) := by
    rw [← mul_div_assoc,eq_div_iff_mul_eq',← pow_add,orientedGrade_add,pow_add]
  have hh := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_pow_eq_pow_val] at hh
  exact hh

/-- Keep the ordinary and signed displacement grades of a chosen
exponent in an equation of Z. -/
def signedSlice (pos : Bool) (d : NCoord p →₀ ℕ) (f : MvPolynomial (NCoord p) ℂ) :=
  weightPiece (orientedGrade pos) (Finsupp.weight (orientedGrade pos) d)
    (weightPiece (fun _ => 1) d.degree f)

/-- Taking both grades preserves vanishing on the circular locus. -/
theorem signedSlice_mem_Zideal (pos : Bool) (d : NCoord (a+b+1) →₀ ℕ)
    (hf : f ∈ Zideal a b) : signedSlice pos d f ∈ Zideal a b :=
  weightPiece_mem (fun _ hx _ hz => orientedGrade_scale pos hx hz)
    (degreePiece_mem_Zideal hf _) _

/-- The support of the signed slice consists exactly of the terms
of the indicated two grades. -/
theorem mem_support_signedSlice {d e : NCoord p →₀ ℕ} {g : MvPolynomial (NCoord p) ℂ} :
    e ∈ (signedSlice pos d g).support ↔ e ∈ g.support ∧ e.degree = d.degree ∧
      signedLength pos e = signedLength pos d := by
  rw [signedSlice,mem_support_weightPiece,mem_support_weightPiece,weight_const_one]
  have h₁ := orientedGrade_weight pos d
  have h₂ := orientedGrade_weight pos e
  constructor
  · rintro ⟨⟨he,hd⟩,h⟩
    exact ⟨he,hd,by rw [hd] at h₂; omega⟩
  · rintro ⟨he,hd,h⟩
    exact ⟨⟨he,hd⟩,by rw [hd] at h₂; omega⟩

end SymFun.HookRibbon.Circular
