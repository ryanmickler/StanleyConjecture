import StanleyConj.HookRibbonPrefixMomentReciprocity
import StanleyConj.HookRibbonPrefixSignaturePair

/-!
# The two interlacing triangles as one square

In `prefix_count.md` §§2 and 6 at `6ea539c`, the row and column
triangles have the same final row. We identify that row with the
diagonal and negate entries so that the order increases in the square.
The pin has zero-based coordinates (a,a).
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixMoment

open PrefixSignature

variable {n k i a b : ℕ}

/-- Vertex set for chains of length n+1 including the common final row. -/
abbrev Grid (n : ℕ) := Fin (n+1) × Fin (n+1)

/-- Place slot i of the row of length k on one side of the diagonal.
Only slots i < k ≤ n+1 are used. -/
def node (n : ℕ) (s : Bool) (k i : ℕ) : Grid n :=
  let u : Fin (n+1) := ⟨min n i,by omega⟩
  let v : Fin (n+1) := ⟨min n (i + (n+1-k)),by omega⟩
  if s then (v,u) else (u,v)

/-- The two copies of the final row have the same vertices. -/
theorem node_top (n i : ℕ) (s : Bool) :
    node n s (n+1) i = node n false (n+1) i := by
  cases s <;> simp [node]

/-- Index a common top entry. -/
def diagonal (n i : ℕ) := node n false (n+1) i

/-- The pin selects the zero between positive and negative entries. -/
def pin (a b : ℕ) : Grid (a+b) := diagonal (a+b) a

/-- The two cover comparisons across each pair of successive rows. -/
def Edge (n : ℕ) (u v : Grid n) : Prop :=
  ∃ (s : Bool) (k i : ℕ), k ≤ n ∧ i < k ∧
    ((u = node n s (k+1) i ∧ v = node n s k i) ∨
     (u = node n s k i ∧ v = node n s (k+1) (i+1)))

/-- Every edge adds one in just one coordinate. -/
theorem edge_step {u v : Grid n} (h : Edge n u v) :
    (u.1.val + 1 = v.1.val ∧ u.2.val = v.2.val) ∨
    (u.1.val = v.1.val ∧ u.2.val + 1 = v.2.val) := by
  obtain ⟨s,k,i,hk,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h <;>
    cases s <;> simp [node] <;> omega

/-- Cantor pairing gives a tie order increasing on each cover. -/
def label (u : Grid n) : ℤ := Nat.pair u.1.val u.2.val

/-- The tie order distinguishes all cells. -/
theorem label_injective (n : ℕ) : Function.Injective (label (n := n)) := by
  intro u v h
  have he := Nat.pair_eq_pair.mp (Nat.cast_injective (R := ℤ) h)
  exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

/-- Increasing one grid coordinate strictly increases its label. -/
theorem label_edge (u v : Grid n) (h : Edge n u v) : label u < label v := by
  unfold label
  apply Int.ofNat_lt.mpr
  rcases edge_step h with ⟨e,f⟩|⟨e,f⟩
  · rw [f]; exact Nat.pair_lt_pair_left _ (by omega)
  · rw [e]; exact Nat.pair_lt_pair_right _ (by omega)

/-- Place both signed chains on the square, reversing signs. -/
def grid (w : Signatures a b) (u : Grid (a+b)) : ℤ :=
  if u.1.val ≤ u.2.val then -w.rows (a+b+1-(u.2.val-u.1.val)) u.1.val
  else -w.cols (a+b+1-(u.1.val-u.2.val)) u.2.val

/-- Reading grid entries in a specified triangle recovers the original chain. -/
theorem grid_node (w : Signatures a b) (s : Bool) (hk : k ≤ a+b+1) (hi : i < k) :
    grid w (node (a+b) s k i) = -(if s then w.cols else w.rows) k i := by
  have u : min (a+b) i = i := by omega
  have v : min (a+b) (i+(a+b+1-k)) = i+(a+b+1-k) := by omega
  cases s
  · simp [grid,node,u,v,show a+b+1-(a+b+1-k) = k by omega]
  by_cases h : k = a+b+1
  · subst k; simp [grid,node,u,w.top]
  simp [grid,node,u,v,show a+b+1-(a+b+1-k) = k by omega,
    show ¬ i+(a+b+1-k) ≤ i by omega]

/-- The interlacing constraints are weak inequalities on the two kinds of edges. -/
theorem grid_fits (w : Signatures a b) : Fits (Edge (a+b)) (pin a b) false (grid w) := by
  constructor
  · rw [pin,diagonal,grid_node w false le_rfl (by omega)]
    simp [w.pin]
  rintro _ _ ⟨s,k,i,hk,hi,h⟩
  have hc : SignedChain (a+b+1) (if s then w.cols else w.rows) := by
    cases s; exact w.rowChain; exact w.colChain
  have ht := hc.step k (by omega) i hi
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [Bool.false_eq_true,ite_false,grid_node w s (by omega : k+1 ≤ a+b+1)
      (by omega : i < k+1),grid_node w s (by omega : k ≤ a+b+1) hi,
      grid_node w s (by omega : k+1 ≤ a+b+1) (by omega : i+1 < k+1)] <;> omega

/-- Recover an entire padded chain from the corresponding triangle. -/
def readGrid (x : Grid n → ℤ) (s : Bool) (k : ℕ) : Signed :=
  fun i => if i < min k (n+1) then -x (node n s (min k (n+1)) i) else 0

/-- The padding, stopping and step conditions hold for each weak grid. -/
theorem chain_readGrid {x : Grid (a+b) → ℤ} (h : Fits (Edge (a+b)) (pin a b) false x)
    (s : Bool) : SignedChain (a+b+1) (readGrid x s) where
  pad k hk i hi := by simp [readGrid,min_eq_left hk,not_lt.mpr hi]
  step k hk i hi := by
    have h₁ := h.2 _ _ ⟨s,k,i,by omega,hi,Or.inl ⟨rfl,rfl⟩⟩
    have h₂ := h.2 _ _ ⟨s,k,i,by omega,hi,Or.inr ⟨rfl,rfl⟩⟩
    simp only [Bool.false_eq_true,ite_false] at h₁ h₂
    simp only [readGrid,min_eq_left hk.le,min_eq_left (by omega : k+1 ≤ a+b+1),ite_eq_left hi,
      ite_eq_left (by omega : i < k+1),ite_eq_left (by omega : i+1 < k+1)]
    omega
  stop k hk := by funext i; simp [readGrid,min_eq_right hk]

/-- A pinned weak grid gives a pair of signed interlacing chains. -/
def ungrid (x : Grid (a+b) → ℤ) (h : Fits (Edge (a+b)) (pin a b) false x) :
    Signatures a b where
  rows := readGrid x false
  cols := readGrid x true
  rowChain := chain_readGrid h false
  colChain := chain_readGrid h true
  top := by funext i; simp [readGrid,node_top _ _ true]
  pin := by
    have hp := h.1
    unfold pin diagonal at hp
    simp [readGrid,hp,show a < a+b+1 by omega]

/-- Reading after placing an array restores even the padded entries. -/
theorem readGrid_grid (w : Signatures a b) (s : Bool) :
    readGrid (grid w) s = if s then w.cols else w.rows := by
  have hc : SignedChain (a+b+1) (if s then w.cols else w.rows) := by
    cases s; exact w.rowChain; exact w.colChain
  funext k i
  have stop : (if s then w.cols else w.rows) k =
      (if s then w.cols else w.rows) (min k (a+b+1)) := by
    rcases le_total k (a+b+1) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,hc.stop k h]
  rw [readGrid,stop]
  split
  next h => rw [grid_node w s (min_le_right _ _) h,neg_neg]
  next h => exact (hc.pad _ (min_le_right _ _) _ (le_of_not_gt h)).symm

/-- Both signed chains, including the common top, are recovered. -/
theorem ungrid_grid (w : Signatures a b) : ungrid (grid w) (grid_fits w) = w :=
  Signatures.ext (readGrid_grid w false) (readGrid_grid w true)

/-- Each vertex belongs to one of the two triangles. -/
theorem exists_node (u : Grid n) : ∃ (s : Bool) (k i : ℕ), k ≤ n+1 ∧ i < k ∧
    node n s k i = u := by
  by_cases h : u.1.val ≤ u.2.val
  · refine ⟨false,n+1-(u.2.val-u.1.val),u.1.val,by omega,by omega,?_⟩
    apply Prod.ext <;> apply Fin.ext <;> simp [node] <;> omega
  refine ⟨true,n+1-(u.1.val-u.2.val),u.2.val,by omega,by omega,?_⟩
  apply Prod.ext <;> apply Fin.ext <;> simp [node] <;> omega

/-- Placing the recovered chains returns every cell of the square. -/
theorem grid_ungrid (x : Grid (a+b) → ℤ) (h : Fits (Edge (a+b)) (pin a b) false x) :
    grid (ungrid x h) = x := by
  funext u
  obtain ⟨s,k,i,hk,hi,rfl⟩ := exists_node u
  rw [grid_node _ s hk hi]
  cases s <;> simp [ungrid,readGrid,min_eq_left hk,hi]

end SymFun.HookRibbon.Circular.PrefixMoment
