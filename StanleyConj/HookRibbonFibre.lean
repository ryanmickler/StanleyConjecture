import StanleyConj.HookRibbonFibrePath
import StanleyConj.HookRibbonPoint

/-!
# Inclusion of the contracted hook fibre ideal in the circular-complex ideal

Codex, `bdd_hook_germ.md` at `52e4bc7`, Theorem 1 and §§3–4. A
polynomial path places each point of the rank-bounded circular complex
in the closure of the open matrix germ at zero pivots. We deduce one
inclusion in `PivotFibre` and its consequence for the skew monomial
point. This argument does not establish reducedness of the scheme fibre,
which is part of `Circular.pivotFibre_holds`.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo UnionCorr Window MvPolynomial

variable {p a b : ℕ}

namespace Fibre

/-- A polynomial vanishing on the open set vanishes along the entire path
if all nonzero parameters land in the open set. Multiplication by the
parameter supplies the missing value at zero before polynomial cancellation. -/
theorem vanishes_on_path {P : YCoord (a+b+1) → Polynomial ℂ}
    (hP : ∀ t : ℂ, t ≠ 0 → point P t ∈ Yopen a b)
    {f : MvPolynomial (YCoord (a+b+1)) ℂ} (hf : f ∈ Yideal a b) :
    aeval P f = 0 := by
  rw [Yideal, mem_vanishingIdeal_iff] at hf
  have h : Polynomial.X * aeval P f = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht, zero_mul]
    have he : (aeval P f).eval t = aeval (point P t) f := by
      unfold point
      simpa only [Polynomial.coe_aeval_eq_eval] using
        comp_aeval_apply P (Polynomial.aeval t) f
    rw [he, hf _ (hP t ht), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero

/-- Every circular complex satisfying the two rank bounds lies in the
zero locus of the open-set ideal after insertion of the two zero pivots. -/
theorem zeroPivots_mem {x : NCoord (a+b+1) → ℂ} (hx : x ∈ Zset a b) :
    zeroPivots x ∈ zeroLocus ℂ (Yideal a b) := by
  obtain ⟨P, h0, hP⟩ := exists_path hx
  rw [← h0, mem_zeroLocus_iff]
  intro f hf
  have h := comp_aeval_apply P (Polynomial.aeval (0 : ℂ)) f
  rw [vanishes_on_path hP hf, map_zero] at h
  unfold point
  simpa only [Polynomial.coe_aeval_eq_eval] using h.symm

/-- A point annihilating an ideal and a coordinate annihilates the
contraction after adjoining that coordinate, under any reindexing. -/
theorem mem_cut {σ τ : Type*} {I : Ideal (MvPolynomial σ ℂ)} {z : σ → ℂ}
    (hz : z ∈ zeroLocus ℂ I) (m : σ) (hm : z m = 0) (j : τ → σ) :
    z ∘ j ∈ zeroLocus ℂ ((I ⊔ Ideal.span {X m}).comap (rename j)) := by
  have h : I ⊔ Ideal.span {X m} ≤ vanishingIdeal ℂ {z} := by
    refine sup_le (fun f hf => (mem_vanishingIdeal_singleton_iff z f).mpr (hz f hf)) ?_
    rw [Ideal.span_singleton_le_iff_mem, mem_vanishingIdeal_singleton_iff, aeval_X]
    exact hm
  intro f hf
  rw [← aeval_rename]
  exact (mem_vanishingIdeal_singleton_iff z _).mp (h hf)

/-- After both contractions every point of `Zset` is still a zero of the
contracted ideal, including the strata of smaller ranks. -/
theorem Zset_le_zeroLocus (a b : ℕ) :
    Zset a b ≤ zeroLocus ℂ
      ((sectionU a b ⊔ Ideal.span {X .Bp}).comap (rename NCoord.toCoord)) := by
  intro x hx
  have hU := mem_cut (zeroPivots_mem hx) .U rfl (fun i => (omitU _ i).val)
  have hV := mem_cut hU .Bp rfl NCoord.toCoord
  have he : (zeroPivots x ∘ (fun i => (omitU _ i).val)) ∘ NCoord.toCoord = x := by
    funext i
    cases i <;> rfl
  rw [he] at hV
  exact hV

end Fibre

/-- The inclusion from the contracted two-pivot ideal into the vanishing
ideal of the rank-bounded circular complex, for all ranks. This proves
the forward inclusion in `PivotFibre` without any regularity assumption. -/
theorem pivotFibre_le_Zideal (a b : ℕ) :
    (sectionU a b ⊔ Ideal.span {X .Bp}).comap (rename NCoord.toCoord) ≤ Zideal a b :=
  le_zeroLocus_iff_le_vanishingIdeal.mp (Fibre.Zset_le_zeroLocus a b)

/-- The same inclusion holds for the radical of the contracted ideal. -/
theorem pivotFibre_radical_le_Zideal (a b : ℕ) :
    ((sectionU a b ⊔ Ideal.span {X .Bp}).comap (rename NCoord.toCoord)).radical ≤
      Zideal a b :=
  (radical_le_vanishingIdeal_zeroLocus (K := ℂ) _).trans
    (vanishingIdeal_anti_mono (Fibre.Zset_le_zeroLocus a b))

/-- The skew monomial point belongs to the reduced closure whenever
the skew diagram has no square and its two edge counts satisfy the
rank bounds. This removes the fibre hypothesis from `yPoint_mem`. -/
theorem yPoint_mem_of_rank_bounds {ν lam : YoungDiagram} (ι : Skew ν lam ≃ Fin (a+b+1))
    (hn : NoSquare ν lam) (hr : skewHEdges ν lam ≤ a) (hs : skewVEdges ν lam ≤ b) :
    ∀ f ∈ Yideal a b, aeval (yPoint ι) f = 0 := by
  have he : yPoint ι = Fibre.zeroPivots (skewPair ι) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact Fibre.zeroPivots_mem ((skewPair_mem_Zset_iff ι).mpr ⟨hn, hr, hs⟩)

end SymFun.HookRibbon
