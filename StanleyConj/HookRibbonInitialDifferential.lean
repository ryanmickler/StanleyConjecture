import StanleyConj.HookRibbonInitialMatching

/-!
# From a sparse differential to a polynomial lift

Codex, `bdd_circular_loops.md` §5 (6)–(8), at 52e4bc7. The input is a
constant pair of matrices in Z with the prescribed signed matching
entries. Additional entries are allowed only at strict increases in
excess of the distance. The path itself and its evaluation at zero are
constructed here. We do not assume a power series lift.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p a b : ℕ} {L R : List (ℕ × ℕ)}

/-- Increase of a vertex potential in the direction of a matrix entry. -/
def heightChange (h : ℕ → ℤ) (c : NCoord p) := h (arrowEnds c).2 - h (arrowEnds c).1

/-- The normalized monomial path of a constant matrix pair. -/
def heightPath (h : ℕ → ℤ) (x : NCoord p → ℂ) (c : NCoord p) : Polynomial ℂ :=
  Polynomial.X ^ (heightChange h c - arrowLength c).toNat * Polynomial.C (x c)

/-- Conjugation by the powers of the potential gives the matrix on
the punctured line. Unused entries need no inequality. -/
theorem heightPath_scale (h : ℕ → ℤ) (x : NCoord p → ℂ)
    (hw : ∀ c, x c ≠ 0 → (arrowLength c : ℤ) ≤ heightChange h c)
    (z : ℂ) (hz : z ≠ 0) :
    (fun c => z ^ arrowLength c * (heightPath h x c).eval z) =
      vertexScale (fun i => (Units.mk0 z hz) ^ h i) x := by
  funext c
  simp only [vertexScale,heightPath,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,div_eq_mul_inv,← zpow_sub]
  by_cases hc : x c = 0
  · simp [hc]
  have he : heightChange h c =
      ((arrowLength c + (heightChange h c - arrowLength c).toNat : ℕ) : ℤ) := by
    have := hw c hc
    omega
  rw [← mul_assoc,← pow_add]
  change _ = (((Units.mk0 z hz) ^ heightChange h c : ℂˣ) : ℂ) * x c
  conv => rhs; arg 1; rw [he,Units.val_zpow_eq_zpow_val,zpow_natCast]
  rfl

/-- A constant square-zero rank-bounded pair with matching entries
and strict excess at all other nonzero entries. This is an algebraic
condition on one potential and two complex matrices. -/
def MatchingDifferential (a b : ℕ) (L R : List (ℕ × ℕ)) : Prop :=
  ∃ (h : ℕ → ℤ) (x : NCoord (a+b+1) → ℂ), x ∈ Zset a b ∧
    (∀ c, MatchedArrow L R c → heightChange h c = arrowLength c ∧
      x c = signedMatching _ L R c) ∧
    ∀ c, ¬ MatchedArrow L R c → x c ≠ 0 → (arrowLength c : ℤ) < heightChange h c

/-- **Polynomial lift of the pair of signed matching matrices.**
After normalization, matched entries are constant and all other
entries are zero or positive powers of the parameter. -/
theorem MatchingDifferential.lift (hd : MatchingDifferential a b L R) :
    DistanceLift a b (signedMatching _ L R) := by
  obtain ⟨h,x,hx,hm,hu⟩ := hd
  have hw (c) (hc : x c ≠ 0) : (arrowLength c : ℤ) ≤ heightChange h c := by
    by_cases he : MatchedArrow L R c
    · exact (hm c he).1.ge
    · exact (hu c he hc).le
  refine ⟨heightPath h x,fun c => ?_,fun z hz => ?_⟩
  · by_cases he : MatchedArrow L R c
    · simp [heightPath,(hm c he).1,(hm c he).2]
    · rw [signedMatching_apply,ite_eq_right he]
      by_cases hc : x c = 0
      · simp [heightPath,hc]
      have hp : (heightChange h c - arrowLength c).toNat ≠ 0 := by
        have := hu c he hc
        omega
      simp only [heightPath,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
        zero_pow hp,zero_mul]
  · rw [heightPath_scale h x hw z hz]
    exact vertexScale_mem _ hx

/-- If the signed matching already has zero products and satisfies
the two rank bounds, the forest potential alone suffices. -/
theorem matchingDifferential_of_mem (hc : compatible (a+b+1) L R = true)
    (hx : signedMatching (a+b+1) L R ∈ Zset a b) : MatchingDifferential a b L R := by
  obtain ⟨h,hh⟩ := compatible_height hc
  exact ⟨h,_,hx,fun c he => ⟨hh c he,rfl⟩,fun c he hn =>
    (hn (by rw [signedMatching_apply,ite_eq_right he])).elim⟩

/-- The two line tests and the sparse differential condition suffice
for facet exclusion. All dependence on the joint geometry occurs
in the existence of the constant differential for each overlay. -/
theorem excludeFacetPowers_of_differentials
    (hd : ∀ S ∈ supports (a+b+1) a b, ∀ T ∈ supports (a+b+1) b a,
      compatible (a+b+1) (label S) (label T) = true →
      MatchingDifferential a b (label S) (label T))
    (h₁ : LineOrbitStandard (a+b+1) a b true) (h₂ : LineOrbitStandard (a+b+1) b a false) :
    ExcludeFacetPowers a b :=
  excludeFacetPowers_of_matchingLifts (fun S hs T ht hc => (hd S hs T ht hc).lift) h₁ h₂

end SymFun.HookRibbon.Circular
