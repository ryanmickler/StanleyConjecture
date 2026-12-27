import StanleyConj.HookRibbonLiftBalance
import StanleyConj.HookRibbonLiftRealize

/-!
# One equal-start crossing in the common diagram

We recover the gap assertion in *Interval bounds and changes of matching in
the hook degeneration*, unpublished `bdd_circular_intervals.md` at
`52e4bc7`, §5, from the planarity of the two witnesses. This identifies the
extra summand in GPT Astra 6.3, *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at `786eebf`,
§1, Lemma 1, equation (1).
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j k z : ℕ} {E D : Perm ℕ} {S T : Finset (LSite p)}

/-- Inputs outside the three changed pairs do not change partners. -/
theorem IsResolution.rest (s : IsResolution E D i j k) (zi : z ≠ i) (zj : z ≠ j)
    (zk : z ≠ k) : D z = E z := by
  rcases s with e|e|e <;> rw [e,trans_apply,swap_apply_of_ne_of_ne] <;> assumption

/-- A test on the endpoints of two distinct resolutions which agrees
on each of their pairs agrees also on the three diameters. -/
theorem resolve_test {F : Perm ℕ} (s : IsResolution E D i j k)
    (t : IsResolution E F i j k) (diff : D ≠ F) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {A B : ℕ → Prop}
    (l : (A i ↔ B (D i)) ∧ (A j ↔ B (D j)) ∧ (A k ↔ B (D k)))
    (r : (A i ↔ B (F i)) ∧ (A j ↔ B (F j)) ∧ (A k ↔ B (F k))) :
    (A i ↔ B (E i)) ∧ (A j ↔ B (E j)) ∧ (A k ↔ B (E k)) := by
  rcases s with e|e|e <;> rcases t with f|f|f <;> subst D F
  all_goals first | exact (diff rfl).elim |
    (simp only [trans_apply,swap_apply_left,swap_apply_right,
      swap_apply_of_ne_of_ne ik.symm jk.symm,swap_apply_of_ne_of_ne ij.symm jk,
      swap_apply_of_ne_of_ne ij ik] at l r; grind only)

/-- The three distinct X inputs occur in increasing order in both
possible cuts of the six endpoints. -/
theorem SixEnds.input_order (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k) :
    i < j ∧ j < k := by
  rw [← x_order hi hj,← x_order hj hk]
  unfold SixEnds at h
  dsimp only at h
  omega

/-- An unchanged chord cannot cross any chord of the diagram.
Its open interval gives the test on both resolutions. -/
theorem SixEnds.unchanged (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k)
    (hz : onLine p a z) (zi : z ≠ i) (zj : z ≠ j) (zk : z ≠ k) :
    ∀ x, onLine p a x →
      uncrossed (Xcoord p z) (Ycoord p (E z)) (Xcoord p x) (Ycoord p (E x)) := by
  have planar {U : Finset (LSite p)} (hu : U ∈ supports p a b)
      (u : IsResolution E (exitPos U) i j k) {x : ℕ} (hx : onLine p a x) (ne : z ≠ x) :
      uncrossed (Xcoord p z) (Ycoord p (E z)) (Xcoord p x) (Ycoord p (exitPos U x)) := by
    have e := extended_uncrossed hu hz hx ne
    rwa [u.rest zi zj zk] at e
  obtain ⟨ij,jk⟩ := h.input_order hi hj hk
  let f := insideArc (Xcoord p z) (Ycoord p (E z))
  have ne : exitPos S ≠ exitPos T := fun e => diff ((exitPos_eq_iff_label_general hs ht).mp e)
  obtain ⟨l,m,r⟩ := resolve_test (A := f ∘ Xcoord p) (B := f ∘ Ycoord p) s t ne
    ij.ne (ij.trans jk).ne jk.ne
    ⟨planar hs s hi zi,planar hs s hj zj,planar hs s hk zk⟩
    ⟨planar ht t hi zi,planar ht t hj zj,planar ht t hk zk⟩
  intro x hx
  rcases eq_or_ne x i with rfl|xi
  · exact l
  rcases eq_or_ne x j with rfl|xj
  · exact m
  rcases eq_or_ne x k with rfl|xk
  · exact r
  rcases eq_or_ne z x with rfl|zx
  · simp [uncrossed,insideArc]
  have eq := planar hs s hx zx
  rwa [s.rest xi xj xk] at eq

/-- Only the two directed copies of the same-colour pair can
contribute. The first colour of the six determines that pair. -/
theorem SixEnds.added_total {σ τ : Perm ℕ} (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k)
    (cut : CutOrders p a E σ τ) :
    (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, addedAt p E x y) = 2 := by
  let U : Finset ℕ := {i,j,k}
  have sub : U ⊆ extendedInputs p a := by
    intro x hx
    simp only [U,mem_insert,mem_singleton] at hx
    rw [mem_extendedInputs]
    rcases hx with rfl|rfl|rfl <;> assumption
  have gone (z : ℕ) (hz : z ∈ extendedInputs p a) (nz : z ∉ U)
      (x : ℕ) (hx : x ∈ extendedInputs p a) : addedAt p E z x = 0 := by
    simp only [U,mem_insert,mem_singleton,not_or] at nz
    have no := h.unchanged hi hj hk hs ht diff s t (mem_extendedInputs.mp hz)
      nz.1 nz.2.1 nz.2.2 x (mem_extendedInputs.mp hx)
    exact ite_eq_right (fun e => e.2 no)
  have sym (x y : ℕ) (hx : onLine p a x) (hy : onLine p a y) :
      addedAt p E x y = addedAt p E y x := by
    by_cases ne : x = y
    · rw [ne]
    exact added_symm (x_ne hx hy ne) xy_ne xy_ne.symm (cut.y_distinct hx hy ne)
  have red : (∑ x ∈ U, ∑ y ∈ U, addedAt p E x y) =
      ∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, addedAt p E x y := by
    calc
      _ = ∑ x ∈ U, ∑ y ∈ extendedInputs p a, addedAt p E x y := by
        apply sum_congr rfl
        intro x hx
        apply sum_subset sub
        intro y hy ny
        rw [sym x y (mem_extendedInputs.mp (sub hx)) (mem_extendedInputs.mp hy)]
        exact gone y hy ny x (sub hx)
      _ = _ := sum_subset sub (fun z hz nz => sum_eq_zero (gone z hz nz))
  rw [← red]
  obtain ⟨ij,jk⟩ := h.input_order hi hj hk
  have ik := ij.trans jk
  have self (u : ℕ) : addedAt p E u u = 0 := by
    simp [addedAt,added,uncrossed,insideArc]
  simp only [U,sum_insert (show i ∉ ({j,k} : Finset ℕ) by simp [ij.ne,ik.ne]),
    sum_insert (show j ∉ ({k} : Finset ℕ) by simp [jk.ne]),sum_singleton,self,
    sym j i hj hi,sym k i hk hi,sym k j hk hj]
  have same {x y : ℕ} (cr : ¬uncrossed (Xcoord p x) (Ycoord p (E x))
      (Xcoord p y) (Ycoord p (E y))) :
      addedAt p E x y =
        if (Xcoord p x < Ycoord p (E x) ↔ Xcoord p y < Ycoord p (E y)) then 1 else 0 := by
    simp [addedAt,added,yEnd,cr]
  obtain ⟨l,m,r⟩ := h.crossings
  rw [same l,same m,same r]
  unfold SixEnds at h
  dsimp only at h
  split_ifs <;> omega

end SymFun.HookRibbon.Circular.Tours
