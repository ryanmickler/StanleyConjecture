import StanleyConj.HookRibbonRidgeTurns

/-!
# The ordinary circular ridge inequality

Codex, *The ridge count for circular complexes*, unpublished
`bdd_circular_ridges.md` at `52e4bc7`, §§5–7, and *Exact prefix and
circular counts*, unpublished `prefix_count.md` at `6ea539c`, §7.

Sum one plus the charge over all facet deletions. A shared ridge
has exactly two completions by opposite tour signs, and their
charges cancel. At a boundary ridge the only charge is at most one.
The sum by facets now gives the combinatorial upper bound in §7.
The reverse inequality from Hilbert series is a separate statement.
-/

namespace SymFun.HookRibbon.Circular

open Finset Tours

variable {a b : ℕ} {R : Finset (Site (a+b+1))}

/-- Distinct ordinary ridges as faces one site short of a facet.
The additive cardinality condition gives no ridges at size one. -/
def circularRidges (a b : ℕ) : Finset (Finset (Site (a+b+1))) :=
  (circularFaces a b).filter fun R => R.card + 1 = (a+b+1)^2-1

/-- These are precisely the distinct results of one-site deletions. -/
theorem mem_circularRidges : R ∈ circularRidges a b ↔
    ∃ F ∈ circularFacets a b, ∃ x ∈ F, F.erase x = R := by
  rw [circularRidges,mem_filter,circularFaces,mem_biUnion]
  constructor
  · rintro ⟨⟨F,hf,h⟩,size⟩
    exact ⟨F,hf,exists_erase_eq (mem_powerset.mp h) (size.trans (card_facet hf).symm)⟩
  · rintro ⟨F,hf,x,hx,rfl⟩
    exact ⟨⟨F,hf,mem_powerset.mpr (erase_subset _ _)⟩,
      (card_erase_add_one hx).trans (card_facet hf)⟩

end SymFun.HookRibbon.Circular

namespace SymFun.HookRibbon.Circular.Tours.Ridge

open Finset

variable {p a b : ℕ} {F G R : Finset (Site (a+b+1))} {x y : Site (a+b+1)}

/-- A pair of a site set and a distinguished site. Membership in
`deletions` requires a facet and a site in that facet. -/
abbrev Incidence (p : ℕ) := Σ _ : Finset (Site p), Site p

/-- The incidences of ordinary facets with their sites. -/
def deletions (a b : ℕ) : Finset (Incidence (a+b+1)) :=
  (circularFacets a b).sigma fun F => F

/-- The face obtained by deleting the distinguished site. -/
def face (u : Incidence p) : Finset (Site p) := u.1.erase u.2

/-- Each deletion gives one unit in addition to its signed charge. -/
def contribution (a b : ℕ) (u : Incidence p) : ℤ := 1 + charge a b u.1 u.2

/-- The incidences over a given ridge. -/
def fiber (a b : ℕ) (R : Finset (Site (a+b+1))) :=
  (deletions a b).filter fun u => face u = R

/-- Membership in the fiber records exactly a facet and its deletion. -/
theorem mem_fiber : (⟨F,x⟩ : Incidence (a+b+1)) ∈ fiber a b R ↔
    (F ∈ circularFacets a b ∧ x ∈ F) ∧ F.erase x = R := by
  rw [fiber,mem_filter,deletions,mem_sigma]
  rfl

/-- At an unshared ridge there is only one incident pair. -/
theorem singleton_fiber (hf : F ∈ circularFacets a b) (hx : x ∈ F)
    (no : ¬ ∃ G ∈ circularFacets a b, G ≠ F ∧ F.erase x ⊆ G) :
    fiber a b (F.erase x) = {⟨F,x⟩} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_fiber.mpr ⟨⟨hf,hx⟩,rfl⟩,?_⟩
  rintro ⟨G,y⟩ h
  obtain ⟨⟨hg,hy⟩,e⟩ := mem_fiber.mp h
  have eq : G = F := by
    by_contra ne
    exact no ⟨G,hg,ne,e ▸ erase_subset y G⟩
  subst G
  rw [(erase_inj F hy).mp e]

/-- **Theorem 1, multiplicity bound.** Once two completions are known,
a third would have tour sign opposite to both of their opposite signs. -/
theorem pair_fiber (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (hx : x ∈ F) (hy : y ∈ G) (ne : x ≠ y) (e : F.erase x = G.erase y) :
    fiber a b (F.erase x) = {⟨F,x⟩,⟨G,y⟩} := by
  apply Subset.antisymm
  · rintro ⟨H,z⟩ h
    obtain ⟨⟨hh,hz⟩,r⟩ := mem_fiber.mp h
    by_cases zx : z = x
    · subst z
      have : H = F := by rw [← insert_erase hz,r,insert_erase hx]
      subst H
      exact mem_insert_self _ _
    by_cases zy : z = y
    · subst z
      have : H = G := by rw [← insert_erase hz,r,e,insert_erase hy]
      subst H
      exact mem_insert_of_mem (mem_singleton_self _)
    have h₁ := opposite_holds a b F hf G hg x hx y hy ne e
    have h₂ := opposite_holds a b H hh F hf z hz x hx zx r
    have h₃ := opposite_holds a b H hh G hg z hz y hy zy (r.trans e)
    by_cases neg : (grid a b).Negative H z
    · exact (h₂.mp neg (h₁.mpr (h₃.mp neg))).elim
    exact (neg (h₂.mpr fun f => neg (h₃.mpr (h₁.mp f)))).elim
  · exact insert_subset (mem_fiber.mpr ⟨⟨hf,hx⟩,rfl⟩)
      (singleton_subset_iff.mpr (mem_fiber.mpr ⟨⟨hg,hy⟩,e.symm⟩))

/-- A ridge contributes at most two, whether it has one or two
extensions. This is where opposite charges and the local bound meet. -/
theorem sum_fiber_le (hr : R ∈ circularRidges a b) :
    ∑ u ∈ fiber a b R, contribution a b u ≤ 2 := by
  obtain ⟨F,hf,x,hx,rfl⟩ := mem_circularRidges.mp hr
  by_cases share : ∃ G ∈ circularFacets a b, G ≠ F ∧ F.erase x ⊆ G
  · obtain ⟨G,hg,ne,sub⟩ := share
    obtain ⟨y,hy,diff,e⟩ := other_repair ne.symm ((card_facet hf).trans (card_facet hg).symm) hx sub
    have neq : (⟨F,x⟩ : Incidence (a+b+1)) ≠ ⟨G,y⟩ := fun h => ne.symm (congrArg Sigma.fst h)
    rw [pair_fiber hf hg hx hy diff e,sum_pair neq]
    change 1 + charge a b F x + (1 + charge a b G y) ≤ 2
    have := cancel hf hg hx hy diff e
    omega
  · rw [singleton_fiber hf hx share,sum_singleton]
    change 1 + charge a b F x ≤ 2
    have := unshared hf hx share
    omega

/-- Summing by distinct ridges bounds the sum of all contributions. -/
theorem bound_by_ridges (a b : ℕ) :
    ∑ u ∈ deletions a b, contribution a b u ≤ 2 * ((circularRidges a b).card : ℤ) := by
  have maps : ∀ u ∈ deletions a b, face u ∈ circularRidges a b := by
    rintro ⟨F,x⟩ h
    obtain ⟨hf,hx⟩ := mem_sigma.mp h
    exact mem_circularRidges.mpr ⟨F,hf,x,hx,rfl⟩
  rw [← sum_fiberwise_of_maps_to (g := face) maps]
  calc
    _ ≤ ∑ _ ∈ circularRidges a b, (2 : ℤ) := sum_le_sum fun _ h => sum_fiber_le h
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- Summing by facets instead gives one unit per site and the two
triangular contributions on each line. -/
theorem sum_by_facets (a b : ℕ) :
    ∑ u ∈ deletions a b, contribution a b u =
      (((a+b+1)^2-1 : ℕ) + ((a : ℤ)*(a+1) + (b : ℤ)*(b+1))) * (circularFacets a b).card := by
  rw [deletions,sum_sigma]
  calc
    _ = ∑ _ ∈ circularFacets a b,
        (((a+b+1)^2-1 : ℕ) + ((a : ℤ)*(a+1) + (b : ℤ)*(b+1))) := by
      refine sum_congr rfl fun F hf => ?_
      change ∑ x ∈ F, (1 + charge a b F x) = _
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_facet hf,facet_total hf]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end SymFun.HookRibbon.Circular.Tours.Ridge

namespace SymFun.HookRibbon.Circular

open Tours.Ridge

/-- **Ordinary ridge charge bound**, before subtracting the number
of incidences. Valid also at either end rank and at size one. -/
theorem circularRidges_charge_bound (a b : ℕ) :
    ((a+b+1)^2-1 + (a*(a+1) + b*(b+1))) * (circularFacets a b).card ≤
      2 * (circularRidges a b).card := by
  have h := bound_by_ridges a b
  rw [sum_by_facets] at h
  exact_mod_cast h

/-- **The ridge inequality of §7** of `bdd_circular_ridges.md` at
`52e4bc7`. For ordinary size `p = a+b+1`, facet size `d = p²-1`,
facet count `f` and distinct ridge count `R`, the combinatorial bound
is `2*d*f ≤ (2*a*b+p-1)*f + 2*R`. No positivity hypothesis on the
ranks is needed. -/
theorem circularRidges_inequality (a b : ℕ) :
    2 * ((a+b+1)^2-1) * (circularFacets a b).card ≤
      (2*a*b+(a+b+1)-1) * (circularFacets a b).card + 2 * (circularRidges a b).card := by
  have sq : (a+b+1)^2 = a*(a+1) + b*(b+1) + 2*a*b + a+b+1 := by ring
  have e : 2 * ((a+b+1)^2-1) =
      (2*a*b+(a+b+1)-1) + ((a+b+1)^2-1 + (a*(a+1) + b*(b+1))) := by omega
  rw [e,add_mul]
  exact Nat.add_le_add_left (circularRidges_charge_bound a b) _

end SymFun.HookRibbon.Circular
