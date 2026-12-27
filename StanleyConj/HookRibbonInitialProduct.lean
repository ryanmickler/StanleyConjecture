import StanleyConj.HookRibbonInitialDistance
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Independent leading-term tests on the two lines

Codex, `bdd_circular_facets.md` §5 at 52e4bc7. Rather than constructing
Gröbner bases of two orbit closures, separate a leading monomial from
smaller monomials by a linear functional on functions on the orbit. The
two functionals work for an arbitrary interleaving of the two sets of
variables in the tie order.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p a b : ℕ} {E : Type} [Fintype E]

/-- A standard exponent for an arbitrary family of points, expressed
directly in terms of the vanishing ideal. -/
def StandardAt (m : MonomialOrder.{0,0} E) (Y : Set (E → ℂ)) (d : E →₀ ℕ) : Prop :=
  ∀ f ∈ vanishingIdeal ℂ Y, f ≠ 0 → m.degree f ≠ d

/-- A standard monomial can be detected linearly on the family of
points while killing all smaller monomials. -/
theorem StandardAt.separate {m : MonomialOrder.{0,0} E} {Y : Set (E → ℂ)} {d : E →₀ ℕ}
    (h : StandardAt m Y d) :
    ∃ L : (Y → ℂ) →ₗ[ℂ] ℂ, L (fun x => powerValue d x.val) ≠ 0 ∧
      ∀ e, e ≺[m] d → L (fun x => powerValue e x.val) = 0 := by
  classical
  let v (e : E →₀ ℕ) (x : Y) := powerValue e x.val
  let A := Submodule.span ℂ (v '' {e | e ≺[m] d})
  have hv : v d ∉ A := by
    intro hmem
    obtain ⟨t,ht,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hmem
    let f : MvPolynomial E ℂ := monomial d 1 - ∑ i : t, monomial i.val (c i)
    have hf : f ∈ vanishingIdeal ℂ Y := by
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      have he := congrFun hc (⟨x,hx⟩ : Y)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,powerValue] at he
      change eval x f = 0
      unfold f
      rw [map_sub,map_sum]
      simp only [eval_monomial,Finsupp.prod_pow,one_mul]
      exact sub_eq_zero.mpr he.symm
    have he (e : E →₀ ℕ) (hde : d ≼[m] e) :
        coeff e f = if d = e then 1 else 0 := by
      unfold f
      rw [coeff_sub,coeff_monomial,coeff_sum,sum_eq_zero,sub_zero]
      intro i _
      have hi : i.val ≺[m] d := ht i.property
      have hn : i.val ≠ e := fun h' => (hi.trans_le hde).ne (congrArg m.toSyn h')
      simp [coeff_monomial,hn]
    have hd : d ∈ f.support := mem_support_iff.mpr (by simp [he d le_rfl])
    have hn : f ≠ 0 := fun h' => by simp [h'] at hd
    apply h f hf hn
    apply m.toSyn.injective
    apply le_antisymm _ (m.le_degree hd)
    by_contra! hlt
    have hne : d ≠ m.degree f := fun hh => hlt.ne (congrArg m.toSyn hh)
    exact m.coeff_degree_ne_zero_iff.mpr hn (by simp [he _ hlt.le,hne])
  obtain ⟨L,hL,hA⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  refine ⟨L,hL,fun e he => ?_⟩
  have hmem : L (v e) ∈ A.map L :=
    Submodule.mem_map.mpr ⟨v e,Submodule.subset_span ⟨e,he,rfl⟩,rfl⟩
  rw [hA,Submodule.mem_bot] at hmem
  exact hmem

/-- The part of an exponent on a specified line. -/
def linePart (pos : Bool) (d : NCoord p →₀ ℕ) : NCoord p →₀ ℕ :=
  d.filter fun c => sitePos (coordSite c) = pos

/-- The two disjoint parts of a monomial recover its exponent. -/
theorem linePart_add (d : NCoord p →₀ ℕ) : linePart true d + linePart false d = d := by
  ext c
  cases h : sitePos (coordSite c) <;> simp [linePart,h]

/-- Put the positive entries of x and the negative entries of y
in one matrix pair. -/
def linePair (x y : NCoord p → ℂ) (c : NCoord p) :=
  if sitePos (coordSite c) then x c else y c

/-- Monomials on a product are products of the two projected monomials. -/
theorem powerValue_pair (d : NCoord p →₀ ℕ) (x y : NCoord p → ℂ) :
    powerValue d (linePair x y) =
      powerValue (linePart true d) x * powerValue (linePart false d) y := by
  rw [powerValue,powerValue,powerValue,← prod_mul_distrib]
  apply prod_congr rfl
  intro c _
  cases h : sitePos (coordSite c) <;> simp [linePair,linePart,h]

/-- Strict decrease for the full order entails strict decrease on
at least one line. This uses only multiplicativity of the order. -/
theorem linePart_lt_or_lt {m : MonomialOrder.{0,0} (NCoord p)} {e d : NCoord p →₀ ℕ}
    (h : e ≺[m] d) : linePart true e ≺[m] linePart true d ∨
      linePart false e ≺[m] linePart false d := by
  by_contra! hn
  have hle := add_le_add hn.1 hn.2
  rw [← map_add,← map_add,linePart_add,linePart_add] at hle
  exact h.not_ge hle

/-- **Product step for the upper bound.** Suppose all pairs of points
from two line families lift in the least-distance degeneration. If the
parts of d are standard on their respective families, then d cannot
lead any equation of Z. -/
theorem standardAt_of_distance_products {Y W : Set (NCoord (a+b+1) → ℂ)}
    (hp : ∀ x ∈ Y, ∀ y ∈ W, DistanceLift a b (linePair x y))
    {d : NCoord (a+b+1) →₀ ℕ}
    (hx : StandardAt (chainOrder _) Y (linePart true d))
    (hy : StandardAt (chainOrder _) W (linePart false d)) :
    StandardAt (chainOrder _) (Zset a b) d := by
  classical
  intro f hf hf0 hd
  obtain ⟨L,hL,hL'⟩ := hx.separate
  obtain ⟨R,hR,hR'⟩ := hy.separate
  let Xv (e : NCoord (a+b+1) →₀ ℕ) (x : Y) := powerValue (linePart true e) x.val
  let Yv (e : NCoord (a+b+1) →₀ ℕ) (y : W) := powerValue (linePart false e) y.val
  have hfirst (y : W) :
      (∑ e ∈ distanceSlice f d, (coeff e f * Yv e y) • Xv e) = 0 := by
    ext x
    have hm := (hp x x.property y y.property).vanish hf
      (d := d) (by subst d; exact fun _ he => chainOrder_minLength he)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Xv,Yv]
    simp_rw [powerValue_pair] at hm
    refine Eq.trans ?_ hm
    exact sum_congr rfl fun _ _ => by ring
  have hsecond : (∑ e ∈ distanceSlice f d, (coeff e f * L (Xv e)) • Yv e) = 0 := by
    ext y
    have he := congrArg L (hfirst y)
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    refine Eq.trans ?_ he
    exact sum_congr rfl fun _ _ => by ring
  have hfinal := congrArg R hsecond
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hfinal
  have hdf : d ∈ f.support := hd ▸ (chainOrder _).degree_mem_support hf0
  rw [sum_eq_single d] at hfinal
  · exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hdf) hL) hR hfinal
  · intro e he hne
    have hle := (chainOrder _).le_degree (mem_filter.mp (mem_filter.mp he).1).1
    rw [hd] at hle
    rcases linePart_lt_or_lt (hle.lt_of_ne (fun h => hne ((chainOrder _).toSyn.injective h)))
      with h|h
    · rw [show L (Xv e) = 0 from hL' _ h,mul_zero,zero_mul]
    · rw [show R (Yv e) = 0 from hR' _ h,mul_zero]
  · exact fun hn => (hn (by simp [distanceSlice,hdf])).elim

end SymFun.HookRibbon.Circular
