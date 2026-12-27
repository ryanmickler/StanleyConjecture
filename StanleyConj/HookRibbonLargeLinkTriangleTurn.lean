import StanleyConj.HookRibbonLargeLinkTriangleGap

/-!
# Reversal for the two components of a single line

This proves the order comparison for the disconnected case of §6 of
GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`
(unpublished). Orient three exterior strands from the first triangle
to the second. They have opposite cyclic orders on the two boundaries,
even if one or more strands are traversed backwards in the tour.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary

variable {V W : Finset ℕ} {X Y r k u : ℕ → ℕ} {x y : ℕ}

/-- A projected exterior edge, with either orientation. -/
def Strand (V : Finset ℕ) (X Y r : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ i ∈ V, (x = Y i ∧ y = X (r i)) ∨ (x = X (r i) ∧ y = Y i)

/-- Charge is linear in a difference of weights. -/
theorem charge_sub (V : Finset ℕ) (Y X r : ℕ → ℕ) (a b f : ℕ → ℤ) :
    charge V Y X r (fun z => a z - b z) f = charge V Y X r a f - charge V Y X r b f := by
  simp only [charge,sub_mul,sum_sub_distrib]

/-- The signed endpoint difference of an oriented strand is
represented by a positive or negative point weight. -/
theorem Strand.weight (h : Strand V X Y r x y) (inj : Set.InjOn r ↑V) :
    ∃ w : ℕ → ℤ, ∀ f, charge V Y (X ∘ r) r w f = f x - f y := by
  obtain ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨point (r i),charge_point inj hi⟩
  · refine ⟨fun z => 0 - point (r i) z,fun f => ?_⟩
    rw [charge_sub _ _ _ _ (fun _ => 0),charge_point inj hi]
    simp [charge]

variable {p a : ℕ} {s : Bool} {T : Finset (Site p)} {C D : Finset ℕ}

/-- A strand oriented from `C` to `D`, independent of the original
direction of the circuit. -/
structure Bridge (T : Finset (Site p)) (s : Bool) (a : ℕ) (C D : Finset ℕ) (r : ℕ → ℕ)
    (x y : ℕ) : Prop where
  left : AtEnd T s C x
  right : AtEnd T s D y
  strand : Strand (active T s a) (Xcoord p) (yEnd T s) r x y

variable {x₁ x₂ x₃ y₁ y₂ y₃ : ℕ}

/-- Any two bridges give a balanced assignment by subtraction.
Each inactive chord has a constant comparison difference on each
component, with possibly different constants on the two components. -/
theorem Bridge.difference (h : Bridge T s a C D r x₁ y₁) (g : Bridge T s a C D r x₂ y₂)
    (ord : OrderedEnds p a (pos T s))
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (inj : Set.InjOn r ↑(active T s a)) :
    ∃ w : ℕ → ℤ, Balanced (active T s a) (extendedInputs p a) (yEnd T s) (Xcoord p) r w ∧
      ∀ f, charge (active T s a) (yEnd T s) (Xcoord p ∘ r) r w f =
        (f x₁ - f y₁) - (f x₂ - f y₂) := by
  obtain ⟨v,hv⟩ := h.strand.weight inj
  obtain ⟨w,hw⟩ := g.strand.weight inj
  have eq (f) : charge (active T s a) (yEnd T s) (Xcoord p ∘ r) r (fun z => v z - w z) f =
      (f x₁ - f y₁) - (f x₂ - f y₂) := by rw [charge_sub,hv,hw]
  refine ⟨_,?_,eq⟩
  intro i hi
  obtain ⟨m,n⟩ := mem_sdiff.mp hi
  have li := mem_extendedInputs.mp m
  have l := L.gap ord li (fun e => n (L.sub e)) h.left g.left
  have d := R.gap ord li (fun e => n (R.sub e)) h.right g.right
  unfold fieldAt at l d
  rw [eq,eq]
  omega

/-- **Reversal on the two triangles.** Three projected strands
joining the components have opposite cyclic orders at their two
ends. This requires full exterior planarity, with no condition on
the order in which the circuit visits the strands. -/
theorem Bridge.reverse (h : Bridge T s a C D r x₁ y₁) (g : Bridge T s a C D r x₂ y₂)
    (z : Bridge T s a C D r x₃ y₃) (ord : OrderedEnds p a (pos T s))
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D) (dis : Disjoint C D)
    (P : Restriction (active T s a) (extendedInputs p a) r k u)
    (pl : Flat (extendedInputs p a) (yEnd T s) (Xcoord p ∘ u)) :
    turn x₁ x₂ x₃ = -turn y₁ y₂ y₃ := by
  obtain ⟨v,hv,ev⟩ := h.difference z ord L R P.active.2.1
  obtain ⟨w,hw,ew⟩ := g.difference z ord L R P.active.2.1
  have eq := P.cancel pl (inactive_flat ord) hv hw
  rw [ev,ew,ew,ew,ew] at eq
  have l := L.separated R ord dis h.left z.left g.right z.right
  have d := R.separated L ord dis.symm h.right z.right g.left z.left
  unfold fieldAt at l d
  have := skew x₃ x₂
  have := skew x₃ x₁
  have := skew x₃ x₃
  have := skew y₃ y₂
  have := skew y₃ y₁
  have := skew y₃ y₃
  unfold turn
  omega

end SymFun.HookRibbon.Circular.Tours.LargeLink
