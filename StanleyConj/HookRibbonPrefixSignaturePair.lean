import StanleyConj.HookRibbonPrefixSignatureJoin

/-!
# Bijection for all prefix multiplicities

The inequalities of `bdd_circular_heights.md` §1 (2) at `52e4bc7`,
in the row and column order of the two full squares. We finish the
signed-chain construction of `prefix_count.md` §2 at `6ea539c`. The
unsigned entries are arbitrary multiplicities and the only rank
assumption is that the size is a+b+1.
-/

namespace SymFun.HookRibbon.Circular.PrefixSignature

variable {n i j k a b : ℕ} {A B : Square n}

/-- The rank and prefix bounds on the two exponent arrays, with rows
and columns in the order of A and the transpose of B. -/
structure Prefix (a b : ℕ) (U V : Square (a+b+1)) : Prop where
  /-- Full first rank. -/
  first : height U (a+b+1) (a+b+1) ≤ a
  /-- Full second rank. -/
  second : height V (a+b+1) (a+b+1) ≤ b
  /-- All nontrivial row prefixes. -/
  rows : ∀ k, 0 < k → k < a+b+1 → height U k (a+b+1) + height V k (a+b+1) ≤ k
  /-- All nontrivial column prefixes. -/
  cols : ∀ k, 0 < k → k < a+b+1 → height U (a+b+1) k + height V (a+b+1) k ≤ k

/-- Any upper bound for the length of a padded row bounds its exact length. -/
theorem HasLength.le_of_fits {r : Row} (h : HasLength r i) (f : Fits k r) : i ≤ k := by
  have := h k
  have := f k le_rfl
  omega

/-- Row prefixes are equivalent to separation at the corresponding step. -/
theorem rows_iff (A B : Square n) (hk : k ≤ n) :
    Separate k ((boundary A).rows k) ((boundary B).rows k) ↔
      height A k n + height B k n ≤ k := by
  have h := tab_length A k n
  have g := tab_length B k n
  simp only [boundary,min_eq_left hk]
  exact separate_iff h g (h.le_of_fits (tab_fits A k n).1) (g.le_of_fits (tab_fits B k n).1)

/-- Column prefixes are equivalent to separation at the corresponding step. -/
theorem cols_iff (A B : Square n) (hk : k ≤ n) :
    Separate k ((boundary A).cols k) ((boundary B).cols k) ↔
      height A n k + height B n k ≤ k := by
  have h := tab_length A n k
  have g := tab_length B n k
  simp only [boundary,min_eq_left hk]
  exact separate_iff h g (h.le_of_fits (tab_fits A n k).2) (g.le_of_fits (tab_fits B n k).2)

/-- The rank test is vanishing at the first forbidden part of the top. -/
theorem rank_iff (A : Square n) (k : ℕ) :
    (boundary A).rows n k = 0 ↔ height A n n ≤ k := by
  simp only [boundary,min_self]
  have := tab_length A n n k
  omega

variable {U V : Square (a+b+1)}

/-- The endpoint cases of row separation follow from the zero axes
and the bounds on full-square ranks. -/
theorem Prefix.row_sep (h : Prefix a b U V) (hk : k ≤ a+b+1) :
    Separate k ((boundary U).rows k) ((boundary V).rows k) := by
  apply (rows_iff U V hk).mpr
  rcases hk.eq_or_lt with rfl|lt
  · exact (Nat.add_le_add h.first h.second).trans (Nat.le_succ _)
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp [height]
  exact h.rows k pos lt

/-- The column separation includes the empty and the full square. -/
theorem Prefix.col_sep (h : Prefix a b U V) (hk : k ≤ a+b+1) :
    Separate k ((boundary U).cols k) ((boundary V).cols k) := by
  apply (cols_iff U V hk).mpr
  rcases hk.eq_or_lt with rfl|lt
  · exact (Nat.add_le_add h.first h.second).trans (Nat.le_succ _)
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp [height]
  exact h.cols k pos lt

/-- Join both boundaries, pinning the common top at the first forbidden
positive part, which is also the first forbidden reversed negative part. -/
def encode (U V : Square (a+b+1)) (h : Prefix a b U V) : Signatures a b where
  rows := combine _ (boundary U).rows (boundary V).rows
  cols := combine _ (boundary U).cols (boundary V).cols
  rowChain := combine_chain (boundary U).rowChain (boundary V).rowChain
  colChain := combine_chain (boundary U).colChain (boundary V).colChain
  top := by simp only [combine,(boundary U).top,(boundary V).top]
  pin := by
    simp only [combine,join,min_self,ite_eq_left (show a < a+b+1 by omega),
      show a+b+1-1-a=b by omega,(rank_iff U a).mpr h.first,(rank_iff V b).mpr h.second]
    simp

/-- Equality of chains may be checked only at the indices through n. -/
theorem Chain.ext {u v : ℕ → Row} (h : Chain n u) (g : Chain n v)
    (e : ∀ k, k ≤ n → u k = v k) : u = v := by
  funext k
  rcases le_total k n with l|l
  · exact e k l
  rw [h.stop k l,g.stop k l,e n le_rfl]

/-- Positive projection inverts the first square's part of the encoding. -/
theorem pos_encode (h : Prefix a b U V) : (encode U V h).pos = boundary U := by
  apply Boundary.ext
  · apply (encode U V h).pos.rowChain.ext (boundary U).rowChain
    intro k hk
    change positive (min k _) (combine _ _ _ k) = _
    rw [combine,min_eq_left hk]
    exact positive_join (h.row_sep hk) ((boundary U).rowChain.fits hk)
  · apply (encode U V h).pos.colChain.ext (boundary U).colChain
    intro k hk
    change positive (min k _) (combine _ _ _ k) = _
    rw [combine,min_eq_left hk]
    exact positive_join (h.col_sep hk) ((boundary U).colChain.fits hk)

/-- Negative projection inverts the second square's part of the encoding. -/
theorem neg_encode (h : Prefix a b U V) : (encode U V h).neg = boundary V := by
  apply Boundary.ext
  · apply (encode U V h).neg.rowChain.ext (boundary V).rowChain
    intro k hk
    change negative (min k _) (combine _ _ _ k) = _
    rw [combine,min_eq_left hk]
    exact negative_join (h.row_sep hk) ((boundary V).rowChain.fits hk)
  · apply (encode U V h).neg.colChain.ext (boundary V).colChain
    intro k hk
    change negative (min k _) (combine _ _ _ k) = _
    rw [combine,min_eq_left hk]
    exact negative_join (h.col_sep hk) ((boundary V).colChain.fits hk)

/-- The pinned entry forces both rank bounds. Separate positive and
negative parts on each chain give all the other prefix inequalities. -/
theorem Signatures.prefix (w : Signatures a b) : Prefix a b (read w.pos) (read w.neg) := by
  constructor
  · rw [← rank_iff,boundary_read]
    change positive (min _ _) (w.rows _) a = 0
    simp [positive,w.pin]
  · rw [← rank_iff,boundary_read]
    change negative (min _ _) (w.rows _) b = 0
    simp [negative,w.pin]
  · intro k _ hk
    rw [← rows_iff _ _ hk.le,boundary_read,boundary_read]
    change Separate k (positive (min k _) (w.rows k)) (negative (min k _) (w.rows k))
    rw [min_eq_left hk.le]
    exact separate_split _ _
  · intro k _ hk
    rw [← cols_iff _ _ hk.le,boundary_read,boundary_read]
    change Separate k (positive (min k _) (w.cols k)) (negative (min k _) (w.cols k))
    rw [min_eq_left hk.le]
    exact separate_split _ _

/-- Rejoin the two projections of any signed chain. -/
theorem SignedChain.combine_project {c : ℕ → Signed} (h : SignedChain n c) :
    combine n (project positive n c) (project negative n c) = c := by
  funext k
  have pad : ∀ i, min k n ≤ i → c k i = 0 := by
    rcases le_total k n with l|l
    · rw [min_eq_left l]
      exact h.pad _ l
    rw [min_eq_right l,h.stop k l]
    exact h.pad _ le_rfl
  exact join_split pad

/-- The reconstructed pair of squares has the prescribed signed chains. -/
theorem encode_read (w : Signatures a b) : encode (read w.pos) (read w.neg) w.prefix = w := by
  apply Signatures.ext
  · change combine _ (boundary _).rows (boundary _).rows = _
    rw [boundary_read,boundary_read]
    exact w.rowChain.combine_project
  · change combine _ (boundary _).cols (boundary _).cols = _
    rw [boundary_read,boundary_read]
    exact w.colChain.combine_project

/-- All pairs of multiplicity arrays satisfying the prefix inequalities. -/
abbrev Inputs (a b : ℕ) :=
  {z : Square (a+b+1) × Square (a+b+1) // Prefix a b z.1 z.2}

/-- **The signed-chain bijection.** Prefix multiplicities correspond
exactly to two interlacing integral chains with a common pinned top row. -/
def prefixEquiv (a b : ℕ) : Inputs a b ≃ Signatures a b where
  toFun z := encode z.val.1 z.val.2 z.property
  invFun w := ⟨(read w.pos,read w.neg),w.prefix⟩
  left_inv := by
    rintro ⟨⟨U,V⟩,h⟩
    apply Subtype.ext
    change (read (encode U V h).pos,read (encode U V h).neg) = (U,V)
    rw [pos_encode,neg_encode,read_boundary,read_boundary]
  right_inv := encode_read

/-- The absolute degree is the sum of the two partition weights at
the common top, equivalently the positive and negative masses. -/
def Signatures.degree (w : Signatures a b) : ℕ :=
  weight (a+b+1) (w.pos.rows (a+b+1)) + weight (a+b+1) (w.neg.rows (a+b+1))

/-- The top weight of a square equals its total multiplicity. -/
theorem boundary_weight (A : Square n) : weight n ((boundary A).rows n) = mass A n n := by
  simp only [boundary,min_self]
  exact tab_weight A le_rfl le_rfl

/-- The bijection preserves total degree, including arbitrary repeated sites. -/
theorem prefixEquiv_degree (z : Inputs a b) :
    (prefixEquiv a b z).degree =
      mass z.val.1 (a+b+1) (a+b+1) + mass z.val.2 (a+b+1) (a+b+1) := by
  change (encode z.val.1 z.val.2 z.property).degree = _
  rw [Signatures.degree,pos_encode,neg_encode,boundary_weight,boundary_weight]

end SymFun.HookRibbon.Circular.PrefixSignature
