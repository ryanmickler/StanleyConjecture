import StanleyConj.HookRibbonConnectedEndpoints

/-!
# Simultaneous choice on a line

The witness argument of Lemma D2 in §2 of the unpublished `shelling.md` at
`787214f`. In the absence of a common choice take the two rejection
witnesses. Their gaps overlap on the third common class. Merge them in a
partition separating the endpoints.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U G H : Finset ℕ} {x y : ℕ → ℕ} {f e t : ℕ} {r : Finset ℕ → ℕ}

/-- The exclusive parts of the two gaps are separated by any moving point
lying in both. A bridge between them would be either an outside chord
over that point or a moving block containing both endpoints. -/
theorem Rejection.noBridge (g : Rejection A U r x y f G) (h : Rejection A U r x y e H)
    (hs : Splits A U x y) (hx : Exposed A U x) (hf : f ∈ U) (he : e ∈ U)
    (hf' : f ∉ H) (he' : e ∉ G) (hle : f ≤ e)
    (ht : t ∈ U) (htg : t ∈ G) (hth : t ∈ H) (hne : x f ≠ x e) : NoBridge x G H := by
  intro u w hu hu' hw hw' eq
  have gg := g.first.1
  have gh := h.first.1
  have ha := gg.1 hu
  have hb := gh.1 hw
  by_cases hm : u ∈ U
  · have hm' := (hs.first ha hb eq).mp hm
    have h₁ := h.single f hf hf' u hm hu'
    have h₂ := g.single w hm' hw' e he he'
    exact hne ((Prod.mk.inj h₁).1.trans (eq.trans (Prod.mk.inj h₂).1))
  have ue : u < e := lt_of_not_ge fun l => he' (gg.2 g.mem hu (hs.sub he) hle l)
  have fw : f < w := lt_of_not_ge fun l => hf' (gh.2 hw h.mem (hs.sub hf) l hle)
  have ut : u < t := lt_of_not_ge fun l => hu' (gh.2 hth h.mem ha l ue.le)
  have tw : t < w := lt_of_not_ge fun l => hw' (gg.2 g.mem htg hb fw.le l)
  exact hx ha hb ht hm ut tw eq

/-- **Lemma D2, simultaneous choice.** On the two splittings there is a
common choice either outside the moving set or at one of its endpoints.
Only the three common classes are needed here, before the arc test. -/
theorem Splits.liftChoice (h : Splits A U x y) (hr : GapRank A r)
    (nx : NC A x) (ny : NC A y) (hx : Bounded A r x) (hy : Bounded A r y) :
    LiftChoice A U r x y := by
  by_contra hn
  obtain ⟨i,hi,_⟩ := h.third 0 0
  obtain ⟨f,hf,hfmin⟩ := exists_min_image U id ⟨i,hi⟩
  obtain ⟨e,he,hemax⟩ := exists_max_image U id ⟨i,hi⟩
  obtain ⟨G,g⟩ := h.rejection hr nx ny hx hy hn ⟨hf,.inl hfmin⟩
  obtain ⟨H,l⟩ := h.rejection hr nx ny hx hy hn ⟨he,.inr hemax⟩
  have bad : ∀ {K}, Tight A r x K → ¬ U ⊆ K := fun {_} => h.noGap hr nx ny hx hy hn
  have he' : e ∉ G := fun hm =>
    bad g.first fun j hj => g.first.1.2 g.mem hm (h.sub hj) (hfmin j hj) (hemax j hj)
  have hf' : f ∉ H := fun hm =>
    bad l.first fun j hj => l.first.1.2 hm l.mem (h.sub hj) (hfmin j hj) (hemax j hj)
  have diff : joint x y f ≠ joint x y e := fun eq => hf' (l.full _ hf eq)
  have cover : U ⊆ G ∪ H := by
    intro j hj
    by_contra hn'
    rw [mem_union,not_or] at hn'
    exact diff ((l.single f hf hf' j hj hn'.2).trans (g.single j hj hn'.1 e he he'))
  obtain ⟨t,ht,htf,hte⟩ := h.third f e
  have tg : t ∈ G := by
    by_contra hm
    exact hte (g.single t ht hm e he he')
  have th : t ∈ H := by
    by_contra hm
    exact htf (l.single t ht hm f hf hf')
  have gu : Gap A (G ∪ H) :=
    g.first.1.union l.first.1 th (by rw [insert_eq_of_mem tg]; exact g.first.1)
  apply bad _ cover
  by_cases hne : x f = x e
  · have hn' : ¬ LiftChoice A U r y x := by
      rintro ⟨j,hj,h₁,h₂⟩
      exact hn ⟨j,hj,h₂,h₁⟩
    have e' : y f ≠ y e := fun eq => diff (Prod.ext hne eq)
    have nb := g.symm.noBridge l.symm h.symm (h.symm.exposed hr ny nx hy hx hn')
      hf he hf' he' (hfmin e he) ht tg th e'
    exact h.toSameOff.symm.tight cover (g.second.merge l.second hr hy gu nb)
  · have nb := g.noBridge l h (h.exposed hr nx ny hx hy hn)
      hf he hf' he' (hfmin e he) ht tg th hne
    exact g.first.merge l.first hr hx gu nb

end SymFun.HookRibbon.Circle
