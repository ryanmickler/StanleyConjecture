import StanleyConj.HookRibbonLoopParityConnected
import StanleyConj.HookRibbonToursPhysicalArcs

/-!
# A closed component in the physical label convention

For §5 of *Exact prefix and circular counts*, unpublished
`prefix_count.md` at `6ea539c`, use the arcs read by `Tours.arcAt`. The
Y index on the top line is the X index on the reflected bottom line. An
A arrow starts at an even position of the first line or an odd position
of the second.
-/

namespace SymFun.HookRibbon.Circular.Tours.LoopParity

open Finset Equiv Equiv.Perm

variable {α β : Type} {p n : ℕ} {f g : ℕ → Bool} {L R : List (ℕ × ℕ)}

/-- A family of unordered arcs in a stack matching is planar on
the physical line in either endpoint order. -/
theorem planar_of_matching {X : α → ℕ} {Y : β → ℕ} {P : α ≃ β}
    (h : Matching f n L) (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j)
    (arcs : ∀ i, (X i,Y (P i)) ∈ L ∨ (Y (P i),X i) ∈ L) : Planar X Y P := by
  have ordered {a b c d : ℕ} (ab : (a,b) ∈ L) (cd : (c,d) ∈ L)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : uncrossed a b c d := by
    have l : a < b := (h.arc _ ab).1
    have r : c < d := (h.arc _ cd).1
    have left : a < c → c < b → d < b := h.planar _ ab _ cd
    have right : c < a → a < d → b < d := h.planar _ cd _ ab
    unfold uncrossed insideArc
    omega
  intro i j ne
  have xx := ix.ne ne
  have yy := iy.ne (P.injective.ne ne)
  have xy := dis i (P j)
  have yx := (dis j (P i)).symm
  rcases arcs i with a | a <;> rcases arcs j with b | b
  · exact ordered a b xx xy yx yy
  · exact (ordered a b xy xx yy yx).symm
  · have e := ordered a b yx yy xx xy
    unfold uncrossed insideArc at *
    tauto
  have e := ordered a b yy yx xy xx
  unfold uncrossed insideArc at *
  tauto

/-- A common closed traversal of the two lists, indexed by X vertices.
The top arc joins I(i) to J(i), and the reflected bottom arc returns
from J(i) to I(σ i). The second inequality counts leftward A arrows. -/
theorem odd_of_arcs [Fintype α] (l : Matching f (2*p) L) (r : Matching g (2*p) R)
    {I J : α → Fin p} (hi : Function.Injective I) (hj : Function.Injective J)
    {σ : Perm α} (cy : σ.IsCycleOn Set.univ) (x : α)
    (top : ∀ i, arcAt p L (I i).val (J i).val)
    (bot : ∀ i, arcAt p R (J i).val (I (σ i)).val) :
    Odd ((univ.filter fun i => (I i).val + (J i).val < p).card +
      (univ.filter fun i => p ≤ (J i).val + (I (σ i)).val).card) := by
  let X (i : α) := physicalX p false (I i).val
  let Y (j : α) := physicalX p true (J j).val
  let A (i : α) := physicalX p true (I i).val
  let B (j : α) := physicalX p false (J j).val
  have inj (s : Bool) (K : α → Fin p) (hk : Function.Injective K) :
      Function.Injective (fun i => physicalX p s (K i).val) := by
    intro i j eq
    apply hk
    exact congrArg Prod.snd (physicalX_injective (p := p)
      (a₁ := (s,K i)) (a₂ := (s,K j)) eq)
  have ix : Function.Injective X := inj false I hi
  have iy : Function.Injective Y := inj true J hj
  have dis (i j : α) : X i ≠ Y j := by simp [X,Y,physicalX]; omega
  have rev (i j : α) : A i ≠ B j := by simp [A,B,physicalX]; omega
  have hp : Planar X Y (Equiv.refl α) := planar_of_matching l ix iy dis top
  have hq' : Planar A B σ.symm := by
    apply planar_of_matching r (inj true I hi) (inj false J hj) rev
    intro i
    have e := bot (σ.symm i)
    rw [σ.apply_symm_apply] at e
    exact e.symm
  have hq : Planar X Y σ.symm := by
    intro i j ne
    have e := hq' i j ne
    simp only [uncrossed,insideArc,X,Y,A,B,physicalX,Bool.false_eq_true,
      ↓reduceIte] at e ⊢
    omega
  have cyc : (relative (Equiv.refl α) σ.symm).IsCycleOn Set.univ := by
    simpa [relative] using cy
  have odd := odd_of_cycle ix iy dis hp hq cyc x
  have t : topA X Y (Equiv.refl α) =
      (univ.filter fun i => (I i).val + (J i).val < p).card := by
    unfold topA
    congr 1
    ext i
    simp [X,Y,physicalX]
    omega
  have b : bottomA X Y σ.symm =
      (univ.filter fun i => p ≤ (J i).val + (I (σ i)).val).card := by
    rw [bottomA,card_filter,card_filter,← Equiv.sum_comp σ
      (fun i => if Y (σ.symm i) < X i then (1 : ℕ) else 0)]
    apply sum_congr rfl
    intro i _
    rw [σ.symm_apply_apply]
    simp only [X,Y,physicalX,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> omega
  rwa [t,b] at odd

end SymFun.HookRibbon.Circular.Tours.LoopParity
