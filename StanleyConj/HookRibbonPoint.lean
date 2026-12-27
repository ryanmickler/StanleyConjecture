import StanleyConj.HookRibbonSkew
import StanleyConj.HookRibbonSection

/-!
# The fixed point and weights before rank reduction

Codex, `bdd_hook_germ.md` §§2–5, (8)–(10), at `52e4bc7` (13 December
2026). We compute the restricted weights from the two skew shifts.
Membership in the closure follows from the pivot fibre hypothesis and
the rank and square conditions.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo UnionCorr Window MvPolynomial

variable {ν lam : YoungDiagram} {a b p : ℕ}

/-- The monomial point before elimination. Both pivots vanish. -/
def yPoint (ι : Skew ν lam ≃ Fin p) : YCoord p → ℂ
  | .A i j => skewPair ι (.A i j)
  | .B j i => skewPair ι (.B j i)
  | .U | .V => 0

/-- Torus map for matrices from one weighted basis to another.
The lists `n,s` give the degrees of the source and target of `A`. -/
def matrixHom (n s : Fin p → TBasis →₀ ℤ) : Wt p →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun v : GBasis p => match v with
    | .row i => -s i
    | .col j => dirWt .x + n j
    | .beta => wt2 1 1).toAddMonoidHom

/-- The two matrix weights are exactly the ratios in §5. -/
theorem matrixHom_weights (n s : Fin (a+b+1) → TBasis →₀ ℤ) (i j : Fin (a+b+1)) :
    matrixHom n s (wY a b (.A i j)) = dirWt .x + n j - s i ∧
    matrixHom n s (wY a b (.B j i)) = dirWt .y + s i - n j := by
  simp [wY, tt, row, col, bet, matrixHom, Finsupp.linearCombination_single, wt2, dirWt]
  constructor <;> abel

/-- The map on characters at the unreduced skew basis. -/
def skewHom (ι : Skew ν lam ≃ Fin p) : Wt p →+ (TBasis →₀ ℤ) :=
  matrixHom (fun i => cellWt (ι.symm i).val) (fun i => cellWt (ι.symm i).val)

/-- The monomial point is fixed. Every coordinate with nonzero value
has zero weight after restriction to the plane torus. -/
theorem yPoint_fixed (ι : Skew ν lam ≃ Fin (a+b+1)) (m : YCoord (a+b+1))
    (h : yPoint ι m ≠ 0) : skewHom ι (wY a b m) = 0 := by
  cases m with
  | U | V => exact (h rfl).elim
  | A i j =>
    have he : (ι.symm i).val = step .x (ι.symm j).val := by
      by_contra hn
      exact h (ite_eq_right hn)
    rw [skewHom, (matrixHom_weights _ _ i j).1, he, WGA.Onto.cellWt_step]
    abel
  | B j i =>
    have he : (ι.symm j).val = step .y (ι.symm i).val := by
      by_contra hn
      exact h (ite_eq_right hn)
    rw [skewHom, (matrixHom_weights _ _ i j).2, he, WGA.Onto.cellWt_step]
    abel

/-- Both pivot characters at the unreduced point, in the additive
plane lattice, as in (8). -/
theorem skewHom_pivots (ι : Skew ν lam ≃ Fin (a+b+1)) :
    skewHom ι (wY a b .U) = wt2 ((a : ℤ)+1) (-b) ∧
    skewHom ι (wY a b .V) = wt2 (-a) ((b : ℤ)+1) := by
  have hd (i : Fin (a+b+1)) : skewHom ι (tt i i) = wt2 1 0 := by
    change skewHom ι (wY a b (.A i i)) = _
    rw [skewHom, (matrixHom_weights _ _ i i).1, add_sub_cancel_right]
    simp [dirWt, wt2]
  have hb : skewHom ι bet = wt2 1 1 := by
    simp [skewHom, matrixHom, bet, Finsupp.linearCombination_single]
  simp only [wY, map_sub, map_sum, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    map_zsmul, hb, wt2_zsmul, wt2_nsmul, wt2_sub]
  push_cast
  constructor <;> congr 1 <;> ring

/-- A zero of the contracted section gives a zero of the original
ideal by inserting a zero coordinate. -/
private theorem vanishes_of_cut {σ τ : Type} [DecidableEq σ] (m : σ)
    (e : τ ≃ {i : σ // i ≠ m}) (I : Ideal (MvPolynomial σ ℂ)) (z : σ → ℂ) (hz : z m = 0)
    (h : ∀ g ∈ (I ⊔ Ideal.span {X m}).comap (rename fun j => (e j).val),
      aeval (fun j => z (e j).val) g = 0) :
    ∀ f ∈ I, aeval z f = 0 := by
  intro f hf
  let g := rename e.symm (KPolyFinite.zeroMap m f)
  have he : rename (fun j => (e j).val) g = rename Subtype.val (KPolyFinite.zeroMap m f) := by
    simp [g, rename_rename, Function.comp_def]
  have hs : f - rename (fun j => (e j).val) g ∈ Ideal.span {X m} := by
    rw [he]
    exact KPolyFinite.sub_rename_zeroMap_mem _ _
  have hg : rename (fun j => (e j).val) g ∈ I ⊔ Ideal.span {X m} := by
    simpa using (I ⊔ Ideal.span {X m}).sub_mem (Ideal.mem_sup_left hf) (Ideal.mem_sup_right hs)
  have h0 : aeval z (rename (fun j => (e j).val) g) = 0 := by
    rw [aeval_rename]
    exact h g hg
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hs
  have := congrArg (aeval z) hq
  rw [map_sub, h0, sub_zero, _root_.map_mul, aeval_X, hz, zero_mul] at this
  exact this

/-- Assuming the scheme fibre identity, the combinatorial conditions
place the actual monomial point in the reduced closure of the open
matrix model. This implication needs no regularity assumption. -/
theorem yPoint_mem (ι : Skew ν lam ≃ Fin (a+b+1)) (hf : PivotFibre a b)
    (hn : NoSquare ν lam) (hr : skewHEdges ν lam ≤ a) (hs : skewVEdges ν lam ≤ b) :
    ∀ f ∈ Yideal a b, aeval (yPoint ι) f = 0 := by
  apply vanishes_of_cut .U (omitU _) _ _ rfl
  apply vanishes_of_cut .Bp (omitV _) _ _ rfl
  intro g hg
  have hc : (fun i => (omitV (a+b+1) i).val) = NCoord.toCoord := by
    funext i
    cases i <;> rfl
  change g ∈ (sectionU a b ⊔ Ideal.span {X .Bp}).comap (rename fun i => (omitV _ i).val) at hg
  rw [hc, (show _ = Zideal a b from hf), Zideal, mem_vanishingIdeal_iff] at hg
  have he : (fun i => yPoint ι (omitU _ (omitV _ i).val).val) = skewPair ι := by
    funext i
    cases i <;> rfl
  rw [he]
  exact hg _ ((skewPair_mem_Zset_iff ι).mpr ⟨hn,hr,hs⟩)

end SymFun.HookRibbon
