import StanleyConj.HookRibbonInitialRectangleDiagonal

/-!
# Standard monomials on independent matching orbits

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). This is the orbit
ideal O, including pairs of labels that have closed components. Apply
the two separating functionals directly on the product, with no lifting
hypothesis.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p a b : ℕ} {L R : List (ℕ × ℕ)} {S T : Finset (LSite p)}

/-- All independent choices of weights and triangular changes on
the two lines of a pair of labels. -/
def orbitPair (p : ℕ) (L R : List (ℕ × ℕ)) : Set (NCoord p → ℂ) :=
  {v | ∃ x ∈ matchingOrbit p true L, ∃ y ∈ matchingOrbit p false R, v = linePair x y}

/-- The product orbit's vanishing ideal O, without a compatibility test. -/
def orbitIdeal (p : ℕ) (L R : List (ℕ × ℕ)) := vanishingIdeal ℂ (orbitPair p L R)

/-- The representative with signs + and − is in the product orbit. -/
theorem signedMatching_mem_orbitPair (p : ℕ) (L R : List (ℕ × ℕ)) :
    signedMatching p L R ∈ orbitPair p L R :=
  ⟨_,⟨fun _ => 1,.base⟩,_,⟨fun _ => -1,.base⟩,rfl⟩

/-- If the two factors of a monomial are standard on their line
families, their product is standard on the paired family. -/
theorem standardAt_linePair {Y W V : Set (NCoord p → ℂ)}
    {m : MonomialOrder.{0,0} (NCoord p)} {d : NCoord p →₀ ℕ}
    (hp : ∀ x ∈ Y, ∀ y ∈ W, linePair x y ∈ V)
    (hx : StandardAt m Y (linePart true d)) (hy : StandardAt m W (linePart false d)) :
    StandardAt m V d := by
  classical
  intro f hf hf0 hd
  obtain ⟨L,hL,hL'⟩ := hx.separate
  obtain ⟨R,hR,hR'⟩ := hy.separate
  let Xv (e : NCoord p →₀ ℕ) (x : Y) := powerValue (linePart true e) x.val
  let Yv (e : NCoord p →₀ ℕ) (y : W) := powerValue (linePart false e) y.val
  have hfirst (y : W) : (∑ e ∈ f.support, (coeff e f * Yv e y) • Xv e) = 0 := by
    ext x
    have hm := mem_vanishingIdeal_iff.mp hf _ (hp x x.property y y.property)
    rw [aeval_eq_eval] at hm
    conv at hm => lhs; arg 2; rw [f.as_sum]
    rw [map_sum] at hm
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Xv,Yv]
    refine Eq.trans ?_ hm
    apply sum_congr rfl
    intro e _
    rw [eval_monomial,Finsupp.prod_pow]
    change _ = coeff e f * powerValue e (linePair x.val y.val)
    rw [powerValue_pair]
    ring
  have hsecond : (∑ e ∈ f.support, (coeff e f * L (Xv e)) • Yv e) = 0 := by
    ext y
    have he := congrArg L (hfirst y)
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    refine Eq.trans ?_ he
    exact sum_congr rfl fun _ _ => by ring
  have hfinal := congrArg R hsecond
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hfinal
  have hdf : d ∈ f.support := hd ▸ m.degree_mem_support hf0
  rw [sum_eq_single_of_mem d hdf] at hfinal
  · exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hdf) hL) hR hfinal
  intro e he hne
  have hle := m.le_degree he
  rw [hd] at hle
  rcases linePart_lt_or_lt (hle.lt_of_ne (fun h => hne (m.toSyn.injective h))) with h|h
  · rw [show L (Xv e) = 0 from hL' _ h,mul_zero,zero_mul]
  · rw [show R (Yv e) = 0 from hR' _ h,mul_zero]

/-- Standardness on the product orbit for every monomial on the
union of the two plane supports, whether compatible or not. -/
theorem orbitPair_standard (hs : S ∈ supports p a b) (ht : T ∈ supports p b a)
    {d : NCoord p →₀ ℕ} (hd : lineSupport true d ⊆ S) (he : lineSupport false d ⊆ T) :
    StandardAt (chainOrder p) (orbitPair p (label S) (label T)) d :=
  standardAt_linePair (fun x hx y hy => ⟨x,hx,y,hy,rfl⟩)
    (lineOrbitStandard_holds p a b true S hs d hd)
    (lineOrbitStandard_holds p b a false T ht d he)

end SymFun.HookRibbon.Circular
