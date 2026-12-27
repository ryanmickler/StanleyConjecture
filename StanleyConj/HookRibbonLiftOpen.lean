import StanleyConj.HookRibbonLiftCost

/-!
# The count at an opening

The correction in GPT Astra 6.3, *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at `786eebf`,
§1, Lemma 1, equation (1). Add one to the correction for each other path
to keep both sides of the count nonnegative.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Classical

variable {p a i j : ℕ} {E σ τ : Perm ℕ}

/-- One plus the contribution of the ends `y,v` to the correction
just before the opening of `x,u`. -/
def opening (x u y v : ℕ) :=
  if x < u then (if v < x then 1 else 0) + (if x ≤ y then 1 else 0)
  else (if y < u then 1 else 0) + (if u ≤ v then 1 else 0)

/-- The additional comparison for a same-colour interleaving. -/
noncomputable def added (x u y v : ℕ) : ℕ :=
  if (x < u ↔ y < v) ∧ ¬uncrossed x u y v then 1 else 0

/-- The additional comparison does not depend on the order in which
the two distinct chords are listed. -/
theorem added_symm {x u y v : ℕ} (xy : x ≠ y) (xv : x ≠ v) (uy : u ≠ y) (uv : u ≠ v) :
    added x u y v = added y v x u := by
  have e : uncrossed x u y v ↔ uncrossed y v x u :=
    ⟨uncrossed_symm xy xv uy uv,uncrossed_symm xy.symm uy.symm xv.symm uv.symm⟩
  unfold added
  split_ifs <;> tauto

/-- The shortest cost of two distinct paths in increasing X order.
If their Y positions are increasing there is one reversal. Otherwise
both reversals are forced precisely when the halves are reversed. -/
def leastPair (x u y v : ℕ) :=
  if u < v then 1 else if x < u ∧ v < y then 2 else 0

set_option maxHeartbeats 1000000 in
/-- **The opening identity for one pair.** The equal-start
interleaving is the only case requiring an additional unit. -/
theorem leastPair_eq {x u y v : ℕ} (xy : x < y) (uv : u ≠ v)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    leastPair x u y v + 1 = opening x u y v + opening y v x u + added x u y v := by
  unfold leastPair opening added uncrossed insideArc
  by_cases l : x < u <;> by_cases r : y < v <;>
    simp [l,r,xy.le,xy.not_ge] <;> split_ifs <;> omega

/-- The unforced comparison is absent on a shortest cut. The lower
bound holds on any cut. -/
theorem pairCost_min {x u y v : ℕ} (ij : i < j) (hj : j < 2*p)
    (ey : u < v ↔ E j < E i) (yv : y ≠ v)
    (hi : p ≤ σ i ↔ x < u) (hj' : p ≤ σ j ↔ y < v) :
    leastPair x u y v ≤ pairCost E σ i j ∧
    (ShortCut p E σ → pairCost E σ i j = leastPair x u y v) := by
  have ne := E.injective.ne ij.ne
  have ns := σ.injective.ne ij.ne
  unfold leastPair pairCost directedCost
  constructor
  · split_ifs <;> omega
  intro short
  have := short ij hj
  split_ifs <;> omega

/-- The two endpoint coordinates for one joined diagram.
The second coordinate below uses the reflected Y frontier. -/
def yEnd (p : ℕ) (E : Perm ℕ) (i : ℕ) := Ycoord p (E i)

/-- The correction attached to a specified opening in a joined diagram. -/
def openingAt (p : ℕ) (E : Perm ℕ) (i j : ℕ) :=
  opening (Xcoord p i) (yEnd p E i) (Xcoord p j) (yEnd p E j)

/-- The same-colour interleaving count for the ordered pair of inputs. -/
noncomputable def addedAt (p : ℕ) (E : Perm ℕ) (i j : ℕ) :=
  added (Xcoord p i) (yEnd p E i) (Xcoord p j) (yEnd p E j)

/-- Only the extra output can be blank on a nonfixed path. -/
theorem CutOrders.output_bound (h : CutOrders p a E σ τ) (hi : onLine p a i) :
    p ≤ E i → E i = p+a := by
  intro ge
  rcases h.blank_output hi.1 ge with ⟨low,_,ne,_⟩|⟨e,_⟩
  · exact (ne (hi.2 low)).elim
  exact e

/-- On extended inputs the comparison of Y positions reverses the
comparison of terminal slots. -/
theorem CutOrders.reverse_order (h : CutOrders p a E σ τ)
    (hi : onLine p a i) (hj : onLine p a j) :
    yEnd p E i < yEnd p E j ↔ E j < E i := by
  have := h.output_bound hi
  have := h.output_bound hj
  unfold yEnd Ycoord
  omega

/-- The Y endpoints of different extended inputs are different. -/
theorem CutOrders.y_distinct (h : CutOrders p a E σ τ)
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j) :
    yEnd p E i ≠ yEnd p E j := by
  rcases lt_or_gt_of_ne (E.injective.ne ne) with l|l
  · exact ((h.reverse_order hj hi).mpr l).ne'
  · exact ((h.reverse_order hi hj).mpr l).ne

/-- For different inputs in increasing order the opening count
gives a lower bound on the pair cost, exact on shortest cuts. -/
theorem CutOrders.opening_lt (h : CutOrders p a E σ τ)
    (hi : onLine p a i) (hj : onLine p a j) (ij : i < j) :
    openingAt p E i j + openingAt p E j i + addedAt p E i j ≤ pairCost E σ i j + 1 ∧
    (ShortCut p E σ → pairCost E σ i j + 1 =
      openingAt p E i j + openingAt p E j i + addedAt p E i j) := by
  have uv := h.y_distinct hi hj ij.ne
  have e := leastPair_eq ((x_order hi hj).mpr ij) uv xy_ne xy_ne xy_ne xy_ne
  have m := pairCost_min ij hj.1 (h.reverse_order hi hj) xy_ne
    (h.block _ hi) (h.block _ hj)
  unfold openingAt addedAt
  rw [← e]
  exact ⟨Nat.add_le_add_right m.1 _,fun s => congrArg (· + 1) (m.2 s)⟩

/-- The pair comparison for either order, with the diagonal correction
that allows summation over the full product of extended inputs. -/
theorem CutOrders.opening_pair (h : CutOrders p a E σ τ)
    (hi : onLine p a i) (hj : onLine p a j) :
    openingAt p E i j + openingAt p E j i + addedAt p E i j ≤
      pairCost E σ i j + 1 + (if i = j then 1 else 0) ∧
    (ShortCut p E σ → pairCost E σ i j + 1 + (if i = j then 1 else 0) =
      openingAt p E i j + openingAt p E j i + addedAt p E i j) := by
  rcases lt_trichotomy i j with l|rfl|l
  · rw [ite_eq_right l.ne,Nat.add_zero]
    exact h.opening_lt hi hj l
  · simp [openingAt,opening,addedAt,added,uncrossed,insideArc,pairCost,directedCost]
    split_ifs <;> omega
  have e : addedAt p E i j = addedAt p E j i :=
    added_symm (x_ne hi hj l.ne') xy_ne xy_ne.symm (h.y_distinct hi hj l.ne')
  rw [ite_eq_right l.ne',Nat.add_zero,pairCost_symm,add_comm (openingAt _ _ i _),e]
  exact h.opening_lt hj hi l

end SymFun.HookRibbon.Circular.Tours
