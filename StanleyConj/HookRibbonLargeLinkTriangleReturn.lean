import StanleyConj.HookRibbonLargeLinkTriangleNames
import StanleyConj.HookRibbonLargeLinkTriangleTable

/-!
# The two-triangle return in six names

For the one-line disconnected case of §6 in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished),
use the two cyclic numberings on the actual active inputs. Reversal
on the exterior strands supplies the mixed turn tests on this return.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary Hexagon

variable {p a : ℕ} {s : Bool} {T : Finset (Site p)} {C D : Finset ℕ} {r k u : ℕ → ℕ}

/-- Two cyclic numberings of disjoint triangles. -/
structure PairedNames (T : Finset (Site p)) (s : Bool) (C D : Finset ℕ) where
  left : TriangleNames T s C
  right : TriangleNames T s D
  dis : Disjoint C D

namespace PairedNames

variable (N : PairedNames T s C D)

/-- Number the first triangle by false and the second by true. -/
def name (x : Input) := if x.1 then N.right.idx x.2 else N.left.idx x.2

/-- Every name identifies a different original input. -/
theorem inj : Function.Injective N.name := by
  rintro ⟨_ | _,i⟩ ⟨_ | _,j⟩ h
  · exact Prod.ext rfl (N.left.inj h)
  · have eq : N.left.idx i = N.right.idx j := h
    exact (disjoint_left.mp N.dis (N.left.mem i) (eq.symm ▸ N.right.mem j)).elim
  · have eq : N.right.idx i = N.left.idx j := h
    exact (disjoint_left.mp N.dis (N.left.mem j) (eq ▸ N.right.mem i)).elim
  · exact Prod.ext rfl (N.right.inj h)

/-- The cyclic numberings enumerate exactly the active inputs. -/
theorem image (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (size : (active T s a).card = 6) : univ.image N.name = active T s a := by
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    rintro ⟨_ | _,i⟩ _
    · exact L.sub (N.left.mem i)
    · exact R.sub (N.right.mem i)
  rw [size,card_image_of_injective _ N.inj]
  simp [Input]

/-- Name the projected exterior return and cut in the same two
numberings. -/
theorem induced {root : ℕ} (size : univ.image N.name = active T s a)
    (bij : Set.BijOn r ↑(active T s a) ↑(active T s a)) (cut : root ∈ active T s a) :
    ∃ (f : Input → Input) (z : Input), N.name z = root ∧ Function.Injective f ∧
      ∀ x, N.name (f x) = r (N.name x) := by
  have mem (x) : N.name x ∈ active T s a := size ▸ mem_image_of_mem N.name (mem_univ x)
  have pre (i) (h : i ∈ active T s a) : ∃ x, N.name x = i := by
    rw [← size] at h
    obtain ⟨x,_,e⟩ := mem_image.mp h
    exact ⟨x,e⟩
  choose f hf using fun x => pre _ (bij.1 (mem x))
  obtain ⟨z,hz⟩ := pre _ cut
  refine ⟨f,z,hz,?_,hf⟩
  intro x y e
  exact N.inj (bij.2.1 (mem x) (mem y) (by rw [← hf,← hf,e]))

/-- The nine mixed comparisons of the finite test follow from
reversal of three bridges and the diameter order on each triangle. -/
theorem mixed (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (ord : OrderedEnds p a (pos T s))
    (P : Restriction (active T s a) (extendedInputs p a) r k u)
    (pl : Flat (extendedInputs p a) (yEnd T s) (Xcoord p ∘ u))
    {f : Input → Input} (hf : ∀ x, N.name (f x) = r (N.name x)) : MixedTurns f := by
  have back (i : Fin 3) (h : (f (true,i)).1 = false) :
      Bridge T s a D C r (yEnd T s (N.right.idx i))
        (Xcoord p (N.left.idx (f (true,i)).2)) := by
    have e := hf (true,i)
    simp [name,h] at e
    exact ⟨⟨_,N.right.mem i,.inr rfl⟩,⟨_,N.left.mem _,.inl rfl⟩,
      ⟨_,R.sub (N.right.mem i),.inl ⟨rfl,congrArg _ e⟩⟩⟩
  have forth (j : Fin 3) (h : (f (false,j)).1 = true) :
      Bridge T s a D C r (Xcoord p (N.right.idx (f (false,j)).2))
        (yEnd T s (N.left.idx j)) := by
    have e := hf (false,j)
    simp [name,h] at e
    exact ⟨⟨_,N.right.mem _,.inl rfl⟩,⟨_,N.left.mem _,.inr rfl⟩,
      ⟨_,L.sub (N.left.mem j),.inr ⟨congrArg _ e,rfl⟩⟩⟩
  have model : ∀ i, Quarter (pin i) (pin (Hexagon.next i)) (pout i) (pout (Hexagon.next i)) := by
    unfold Quarter
    decide +kernel
  intro i j h g v
  have eq := (back i h).reverse (back _ g) (forth j v) ord R L N.dis.symm P pl
  have yyx := turns_eq (X := yEnd T s ∘ N.right.idx) (Y := Xcoord p ∘ N.right.idx)
    (X' := pout) (Y' := pin) (fun t => Quarter.rotate (N.right.cycle t))
    (fun t => (model t).rotate) i (Hexagon.next i) (f (false,j)).2
  have xxy := turns_eq (X := Xcoord p ∘ N.left.idx) (Y := yEnd T s ∘ N.left.idx)
    N.left.cycle model (f (true,i)).2 (f (true,Hexagon.next i)).2 j
  exact yyx.symm.trans (eq.trans (congrArg Neg.neg xxy))

end PairedNames

end SymFun.HookRibbon.Circular.Tours.LargeLink
