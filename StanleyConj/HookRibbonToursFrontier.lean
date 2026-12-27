import StanleyConj.HookRibbonToursHeight
import StanleyConj.HookRibbonToursSorting

/-!
# Rectangular chain lengths at each cut of the frontier

We prove equations (4) and (5) of Lemma 4 in Codex's unpublished
`bdd_circular_chains.md`, §3 at `52e4bc7`. We keep prefix counts along
the entire frontier. At vertex `(i,j)` the cut comes after `p+i-j`
positions and the count plus the rectangular chain maximum is the number
of eligible columns below `i`. This includes both edges of the square
and empty rectangles.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p s i j t : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- The comparison at row `j`, column `i` changes just the prefix of
length `p+i-j`. -/
theorem lower_cell (hi : i < p) (hj : j < p) :
    lower p (p*j+i) + 1 = p+i-j := by
  have h := Nat.mul_le_mul_left p hj
  rw [Nat.mul_succ] at h
  have ht : p*j+i < p*p := by omega
  have hp : 0 < p := by omega
  simp only [lower,cell,ht,ite_true,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.mul_add_div hp,Nat.div_eq_of_lt hi]
  omega

/-- The contact decision at a comparison is exactly the membership of
the site with the specified colour and indices. -/
theorem contact_cell (S : Finset (LSite p)) (c : Bool) (hi : i < p) (j : ℕ) :
    contactAt S c (p*j+i) = true ↔ ∃ x ∈ S, x.col = c ∧ x.src.val = i ∧ x.tgt.val = j := by
  rw [contactAt,decide_eq_true_eq]
  have hp : 0 < p := by omega
  constructor
  · rintro ⟨x,hx,hc,e⟩
    rw [Nat.add_comm (p*j)] at e
    have col := congrArg (· % p) e
    have row := congrArg (· / p) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.src.isLt,Nat.mod_eq_of_lt hi] at col
    simp only [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt x.src.isLt,Nat.div_eq_of_lt hi,
      zero_add] at row
    exact ⟨x,hx,hc,col,row⟩
  · rintro ⟨x,hx,hc,he,he'⟩
    exact ⟨x,hx,hc,by rw [he,he',Nat.add_comm]⟩

/-- The count identity at the newly processed corner follows from the
three old corners. The split prefix is unchanged at a contact. -/
theorem corner (hi : i < p) (hj : j < p)
    (diag : countGE (sorted S c (p*j+i)) (p+s) (p+i-j) + height S c s i j = i-s)
    (left : countGE (sorted S c (p*j+i)) (p+s) (p+i-(j+1)) + height S c s i (j+1) = i-s)
    (bot : countGE (sorted S c (p*j+i)) (p+s) (p+(i+1)-j) + height S c s (i+1) j = i+1-s) :
    countGE (sorted S c (p*j+i+1)) (p+s) (p+(i+1)-(j+1)) +
      height S c s (i+1) (j+1) = i+1-s := by
  have cell := lower_cell hi hj
  rw [show p+(i+1)-(j+1) = p+i-j by omega]
  cases he : contactAt S c (p*j+i)
  · have hn := mt (contact_cell S c hi j).mpr (by simp [he])
    rw [← cell,sorted_empty he (by omega),height_empty hn]
    rw [show lower p (p*j+i) = p+i-(j+1) by omega,
      show p+i-(j+1)+2 = p+(i+1)-j by omega]
    omega
  · rw [sorted,ite_eq_left he]
    by_cases hs : s ≤ i
    · obtain ⟨x,hx,hc,ec,er⟩ := (contact_cell S c hi j).mp he
      rw [height_contact hx hc ec er hs]
      omega
    · have := height_width S c s (i+1) (j+1)
      omega

/-- The cut identity at a vertex of the frontier at time `t`. -/
def cut (S : Finset (LSite p)) (c : Bool) (s t i j : ℕ) : Prop :=
  countGE (sorted S c t) (p+s) (p+i-j) + height S c s i j = i-s

/-- A comparison preserves the identity at any other cut. -/
theorem cut.stable {x y : ℕ} (h : cut S c s (p*j+i) x y)
    (hi : i < p) (hj : j < p) (hne : p+x-y ≠ p+i-j) :
    cut S c s (p*j+i+1) x y := by
  unfold cut at *
  rw [sorted_stable _ _ _ _ (by rw [lower_cell hi hj]; exact hne)]
  exact h

/-- At the start of row `j` the frontier includes the left edge above
that row, the horizontal line across it and the right edge below it. -/
structure RowCuts (S : Finset (LSite p)) (c : Bool) (s j : ℕ) : Prop where
  left : ∀ y, j ≤ y → y ≤ p → cut S c s (p*j) 0 y
  base : ∀ x, x ≤ p → cut S c s (p*j) x j
  right : ∀ y, y ≤ j → cut S c s (p*j) p y

/-- The frontier after processing the first `i` cells of row `j`. -/
structure CellCuts (S : Finset (LSite p)) (c : Bool) (s i j : ℕ) : Prop where
  left : ∀ y, j+1 ≤ y → y ≤ p → cut S c s (p*j+i) 0 y
  top : ∀ x, x ≤ i → cut S c s (p*j+i) x (j+1)
  base : ∀ x, i ≤ x → x ≤ p → cut S c s (p*j+i) x j
  right : ∀ y, y ≤ j → cut S c s (p*j+i) p y

/-- Induction along one row, updating the unique split prefix. -/
theorem cells (h : RowCuts S c s j) (hj : j < p) (hi : i ≤ p) : CellCuts S c s i j := by
  induction i with
  | zero =>
    exact ⟨fun y hy => h.left y (by omega),
      fun x hx => by rw [Nat.eq_zero_of_le_zero hx]; exact h.left _ (by omega) hj,
      fun x _ => h.base x,h.right⟩
  | succ i ih =>
    have a := ih (by omega)
    refine ⟨fun y hy hy' => (a.left y hy hy').stable hi hj (by omega),?_,
      fun x hx hx' => (a.base x (by omega) hx').stable hi hj (by omega),
      fun y hy => (a.right y hy).stable hi hj (by omega)⟩
    intro x hx
    rcases Nat.eq_or_lt_of_le hx with rfl | lt
    · exact corner hi hj (a.base i le_rfl (by omega)) (a.top i le_rfl) (a.base _ (by omega) hi)
    · exact (a.top x (by omega)).stable hi hj (by omega)

/-- Induction from the initial blanks and ordered sources across all rows. -/
theorem rows (S : Finset (LSite p)) (c : Bool) (s : ℕ) (hj : j ≤ p) : RowCuts S c s j := by
  induction j with
  | zero =>
    have left (y : ℕ) : cut S c s (p*0) 0 y := by
      have := height_width S c s 0 y
      simp only [cut,Nat.mul_zero,sorted,countGE_refl]
      omega
    have base (x : ℕ) : cut S c s (p*0) x 0 := by
      simp only [cut,Nat.mul_zero,sorted,countGE_refl,height_bottom]
      omega
    exact ⟨fun y _ _ => left y,fun x _ => base x,
      fun y hy => by rw [Nat.eq_zero_of_le_zero hy]; exact base p⟩
  | succ j ih =>
    have a := cells (ih (by omega)) hj (le_refl _)
    refine ⟨?_,?_,?_⟩ <;> intro x <;> rw [Nat.mul_succ]
    · exact a.left x
    · exact a.top x
    · intro hx
      rcases Nat.eq_or_lt_of_le hx with rfl | lt
      · exact a.top p le_rfl
      · exact a.right x (by omega)

/-- **Lemma 4, equation (4).** The number reaching the first `i` top
positions plus the maximum chain length on the source interval equals
the interval width. -/
theorem top_count (S : Finset (LSite p)) (c : Bool) (s : ℕ) (hi : i ≤ p) :
    countGE (sorted S c (p*p)) (p+s) i + height S c s i p = i-s := by
  have h := (rows S c s (le_refl p)).base i hi
  simpa only [cut,Nat.add_sub_cancel_left] using h

/-- **Lemma 4, equation (5), prefix form.** Removing the first `j` right
exits from the count of eligible inputs removes exactly the maximum
chain length in the corresponding rectangle. -/
theorem right_count (S : Finset (LSite p)) (c : Bool) (s : ℕ) (hj : j ≤ p) :
    countGE (sorted S c (p*p)) (p+s) (2*p-j) + height S c s p j = p-s := by
  rw [two_mul]
  exact (rows S c s (le_refl p)).right j hj

end SymFun.HookRibbon.Circular.Tours
