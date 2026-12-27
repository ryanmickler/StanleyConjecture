import StanleyConj.HookRibbonFibre
import StanleyConj.HookRibbonFibreOrderPath

/-!
# Powers of the second pivot on the first section

For the two pivots of Codex, `bdd_hook_germ.md` at `52e4bc7`, §§3–4, we
prove a consequence of the scheme fibre identity `PivotFibre`. If `V^m f`
vanishes on the first scheme section, then `f` belongs to the ideal of the
second section before contraction. The argument uses the paths with
unequal orders in `HookRibbonFibreOrderPath`. Vanishing on the
rank-bounded circular complex is proved without assuming `PivotFibre`.
Only the last ideal membership uses this hypothesis, which
`Circular.pivotFibre_holds` proves in all ranks.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo UnionCorr

variable {p a b : ℕ}

namespace Fibre

/-- Restriction of the coordinates `A,B,V` to a pair of matrices at `V=0`. -/
def zeroV (x : NCoord p → ℂ) : Coord p → ℂ :=
  zeroPivots x ∘ fun i => (omitU _ i).val

open Polynomial in
/-- If `U` divides `V^m F` on a path with pivot orders `(m+1)n` and `n>0`,
then `F` vanishes at zero. Cancel the common power before evaluating. -/
theorem eval_zero_of_dvd {n m : ℕ} {c : ℂ} (hn : n ≠ 0) (hc : c ≠ 0)
    (F : Polynomial ℂ)
    (hd : Polynomial.C c * Polynomial.X ^ ((m+1)*n) ∣
      (Polynomial.C c⁻¹ * Polynomial.X ^ n)^m * F) :
    F.eval 0 = 0 := by
  obtain ⟨G, hG⟩ := hd
  have he : C c⁻¹ ^ m * F = C c * X^n * G := by
    apply mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero n (X_ne_zero (R := ℂ))))
    calc
      _ = (C c⁻¹ * X^n)^m * F := by rw [mul_pow]; ring
      _ = C c * X ^ ((m+1)*n) * G := hG
      _ = _ := by rw [Nat.succ_mul, pow_add, Nat.mul_comm m n, pow_mul]; ring
  have h0 := congrArg (eval (0 : ℂ)) he
  simp only [eval_mul, eval_pow, eval_C, eval_X, zero_pow hn, mul_zero, zero_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (inv_ne_zero hc))

open MvPolynomial

/-- On a polynomial path whose punctured line lies in the open set, every
element of the first section ideal restricts to a multiple of `U`. -/
theorem dvd_of_mem_sectionU {P : YCoord (a+b+1) → Polynomial ℂ}
    (hP : ∀ t : ℂ, t ≠ 0 → point P t ∈ Yopen a b)
    {g : MvPolynomial (Coord (a+b+1)) ℂ} (hg : g ∈ sectionU a b) :
    P .U ∣ aeval (P ∘ fun i => (omitU _ i).val) g := by
  change rename (fun i => (omitU _ i).val) g ∈ Yideal a b ⊔ Ideal.span {X .U} at hg
  obtain ⟨f, hf, u, hu, hsum⟩ := Submodule.mem_sup.mp hg
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hu
  have he := congrArg (aeval P) hsum
  rw [map_add, vanishes_on_path hP hf, zero_add, hq, _root_.map_mul, aeval_X, aeval_rename] at he
  exact ⟨aeval P q, he.symm⟩

/-- A class killed by any power of the second pivot on the first section
vanishes at every rank-bounded circular complex. No fibre identity or
regularity assumption is needed for this pointwise statement. -/
theorem vanishes_of_Bp_pow_mul_mem {f : MvPolynomial (Coord (a+b+1)) ℂ} {m : ℕ}
    (hf : X Coord.Bp ^ m * f ∈ sectionU a b) {x : NCoord (a+b+1) → ℂ}
    (hx : x ∈ Zset a b) : aeval (zeroV x) f = 0 := by
  obtain ⟨P, n, c, hn, hc, h0, hP, hU, hV⟩ := exists_orderPath hx m
  let Q := P ∘ fun i => (omitU _ i).val
  have hd := dvd_of_mem_sectionU hP hf
  rw [_root_.map_mul, map_pow, aeval_X] at hd
  change P .U ∣ P .V ^ m * aeval Q f at hd
  rw [hU, hV] at hd
  have he := comp_aeval_apply Q (Polynomial.aeval (0 : ℂ)) f
  have hF := eval_zero_of_dvd hn hc _ hd
  simp only [Polynomial.coe_aeval_eq_eval, hF] at he
  have heq : (fun i => (Q i).eval 0) = zeroV x := by
    unfold zeroV
    rw [← h0]
    rfl
  rw [heq] at he
  exact he.symm

/-- A polynomial in the first-section variables differs from its restriction
to `V=0`, viewed in the same ring, by a multiple of `V`. The restricted
polynomial uses the matrix coordinates of `Zideal`. -/
theorem exists_restriction (f : MvPolynomial (Coord p) ℂ) :
    ∃ g : MvPolynomial (NCoord p) ℂ, f - rename NCoord.toCoord g ∈ Ideal.span {X Coord.Bp} := by
  let g := rename (omitV p).symm (KPolyFinite.zeroMap Coord.Bp f)
  refine ⟨g, ?_⟩
  have hj : NCoord.toCoord = (fun i => (omitV p i).val) := by
    funext i
    cases i <;> rfl
  have he : rename NCoord.toCoord g =
      rename Subtype.val (KPolyFinite.zeroMap Coord.Bp f) := by
    rw [hj]
    simp [g, rename_rename, Function.comp_def]
  rw [he]
  exact KPolyFinite.sub_rename_zeroMap_mem _ _

/-- Assuming the scheme fibre identity, vanishing on all rank-bounded
pairs at `V=0` implies membership in the ideal before contraction. -/
theorem mem_sup_of_vanishes (h : PivotFibre a b) {f : MvPolynomial (Coord (a+b+1)) ℂ}
    (hf : ∀ x ∈ Zset a b, aeval (zeroV x) f = 0) :
    f ∈ sectionU a b ⊔ Ideal.span {X Coord.Bp} := by
  obtain ⟨g, hg⟩ := exists_restriction f
  have hz : g ∈ Zideal a b := by
    rw [Zideal, mem_vanishingIdeal_iff]
    intro x hx
    have he : zeroV x ∘ NCoord.toCoord = x := by
      funext i
      cases i <;> rfl
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hg
    have h0 := congrArg (aeval (zeroV x)) hq
    rw [map_sub, hf x hx, aeval_rename, he, _root_.map_mul, aeval_X,
      show zeroV x Coord.Bp = 0 from rfl, zero_mul, zero_sub, neg_eq_zero] at h0
    exact h0
  rw [← (show _ = Zideal a b from h)] at hz
  have hren : rename NCoord.toCoord g ∈ sectionU a b ⊔ Ideal.span {X Coord.Bp} := hz
  simpa only [sub_add_cancel] using
    (sectionU a b ⊔ Ideal.span {X Coord.Bp}).add_mem (Ideal.mem_sup_right hg) hren

end Fibre

open MvPolynomial

/-- Assuming `PivotFibre`, any polynomial killed by a power of the second
pivot modulo the first section belongs to the sum of that section ideal
and the principal ideal of the second pivot. This holds for every power,
including zero, without assuming `VRegular`. -/
theorem mem_sectionU_sup_of_Bp_pow_mul_mem (h : PivotFibre a b)
    (f : MvPolynomial (Coord (a+b+1)) ℂ) (m : ℕ)
    (hf : X Coord.Bp ^ m * f ∈ sectionU a b) :
    f ∈ sectionU a b ⊔ Ideal.span {X Coord.Bp} :=
  Fibre.mem_sup_of_vanishes h (fun _ hx => Fibre.vanishes_of_Bp_pow_mul_mem hf hx)

end SymFun.HookRibbon
