import StanleyConj.MacdonaldFlowEndpoint

/-!
# Wall factors of the terminal product of a cleared operator word

This module is the first of three steps in the proof of the wall factorization of the
cleared Macdonald operator numerator, `MacdonaldFlow.Wall.numerator_factorization` in
`MacdonaldFlowWalls`. It treats the terminal product of one shift history. The change of
the same quantities at one operator step is in `MacdonaldWallWalk`, and the induction over
the steps of a word is in `MacdonaldFlowWalls`.

**Parameters and nodes.** Work in QQt = ℚ(q, t) with u := t⁻¹ and β := q/t. Fix n and two
lists of arbitrary elements of QQt, the source nodes X = (X₀, …, X_{n−1}) and the sink
nodes Z = (Z₀, …, Z_{n−1}). A lattice box is a pair (r, l) of a sink and a source, with
node product Z_r X_l. Fix the capacity s. A site is a box together with a level h with
0 ≤ h < s.

**Terminal product.** A shift vector a : Fin n → ℕ records how many times each source column
has been selected. At a site with node product v and level h whose source column has been
selected a times, the site factor is φ_h(a, v) := 1 − u^h v/β if h < a and 1 − u^h v otherwise
(`MacdonaldFlow.Wall.site`). The terminal product T(a) (`MacdonaldFlow.Wall.terminal`) is the
product over all boxes (r, l) of the cleared box factor (`MacdonaldFlow.clearedBox`) at shift
a_l and node product Z_r X_l. If a_l ≤ s for every l, it is the product of φ_h(a_l, Z_r X_l)
over all sites (r, l, h).

**Walls.** Fix a pivot box (i, j) and a level p < s. The upper wall is u^p Zᵢ Xⱼ = 1 and the
lower wall is u^p Zᵢ Xⱼ = β (`MacdonaldFlow.Wall.Side`). The double star of (i, j) is the set
of boxes in lattice row i or lattice column j, with (i, j) counted once. The marked levels are
h ≤ p on the upper wall and h ≥ p on the lower wall. At a site with node product v and level
h, the forced factor F_h(v) (`MacdonaldFlow.Wall.forced`) is 1 − u^h v/β on the upper wall and
1 − u^h v on the lower wall, and the other factor O_h(v) (`MacdonaldFlow.Wall.other`) is the
remaining one of these two factors. The window product W (`MacdonaldFlow.Wall.windowProduct`)
is the product of the forced factors over the double star and the marked levels below s:

  upper wall: W = ∏_{(r,l)} ∏_{h=0}^{p} (1 − u^h Z_r X_l/β),
  lower wall: W = ∏_{(r,l)} ∏_{h=p}^{s−1} (1 − u^h Z_r X_l),

where (r, l) runs over the double star. It depends on the pivot, the level and the nodes, and
not on the word or the shift history.

**Walks.** For a column l ≠ j let k := aⱼ and a := a_l. The walk of l is the difference a − k.
A marked level h is crossed when a − k < h − p on the upper wall and when a − k > h − p on the
lower wall (`MacdonaldFlow.Wall.crossed`). The potential Θ(a) (`MacdonaldFlow.Wall.potential`)
of a shift vector is the product, over l ≠ j and over the crossed marked levels h < s, of the
quotient F_h(v)/O_h(v) at the site (i, l, h), where v = Zᵢ X_l.

**Main result.** `MacdonaldFlow.Wall.extract_terminal`: on either wall with p < s, for every
shift vector a with all entries at most s,

  Θ(a) T(a) = W · T'(a).

The residual terminal product T'(a) (`MacdonaldFlow.Wall.residualTerminal`) is an explicit
product over sites. It is zero when the pivot count aⱼ fails the wall test, which asks for
aⱼ > p on the upper wall and aⱼ ≤ p on the lower wall. The identity holds in QQt for arbitrary
values of the other nodes, with Lean's convention x/0 = 0 for the quotients that occur.

**Sources.** The note *Wall factorization on a single route triangulation*,
`bdd_route_walls.md`, §4, Theorem 5, (11)–(14), on the unpushed branch
`codex/bdd-circular-lattice` (commit `b0e09dd`). The terminal product is (6) in §3 of the note
*A lattice sum for every integral Macdonald pairing*, `bdd_triple_kernel.md`, on the same
unpushed branch (commit `f8eca6e`). On this branch §3, "Wall restrictions", of
`notes/inprogress/macdonald_flow_polytope/construction_record.md`, subsection "The finite
operator and the physical nodes", records the Lean results.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

/-- The two kinds of wall at a pivot box (i, j) and a zero-based level p. With u = t⁻¹ and
β = q/t, the upper wall is u^p Zᵢ Xⱼ = 1 and the lower wall is u^p Zᵢ Xⱼ = β. The results of
this module apply to the cleared terminal product of capacity s when p < s. -/
inductive Side
  /-- The upper wall u^p Zᵢ Xⱼ = 1. -/
  | upper
  /-- The lower wall u^p Zᵢ Xⱼ = β. -/
  | lower
deriving DecidableEq

open Side

/-- The value of the shifted pivot product u^p Zᵢ Xⱼ on a wall: 1 on the upper wall and β
on the lower wall. -/
def target : Side → QQt
  | upper => 1
  | lower => beta

/-- The marked levels of a wall at level p: the levels h ≤ p on the upper wall and the levels
h ≥ p on the lower wall. The level p is marked on both walls. Together with the bound h < s
in `windowProduct` these are the levels of the forced factors. -/
def marked (side : Side) (p h : ℕ) : Prop :=
  match side with
  | upper => h ≤ p
  | lower => p ≤ h

/-- Whether a level is marked is decidable. -/
instance (side : Side) (p h : ℕ) : Decidable (marked side p h) := by
  unfold marked
  cases side <;> infer_instance

/-- The site factor φ_h(a, v) at level h of a site with node product v when its source column
has been selected a times: 1 − u^h v/β if h < a, and 1 − u^h v otherwise. -/
def site (a h : ℕ) (v : QQt) : QQt :=
  if h < a then 1 - u ^ h * v / beta else 1 - u ^ h * v

/-- The forced factor F_h(v) at level h of a site with node product v: 1 − u^h v/β on the upper
wall and 1 − u^h v on the lower wall. The window product consists of these factors. -/
def forced (side : Side) (h : ℕ) (v : QQt) : QQt :=
  match side with
  | upper => 1 - u ^ h * v / beta
  | lower => 1 - u ^ h * v

/-- The other factor O_h(v) at level h of a site with node product v, the one that is not forced
on the given wall: 1 − u^h v on the upper wall and 1 − u^h v/β on the lower wall. -/
def other (side : Side) (h : ℕ) (v : QQt) : QQt :=
  match side with
  | upper => 1 - u ^ h * v
  | lower => 1 - u ^ h * v / beta

/-- The quotient F_h(v)/O_h(v) of the forced factor by the other factor at level h, with Lean's
convention x/0 = 0. -/
def ratio (side : Side) (h : ℕ) (v : QQt) : QQt :=
  forced side h v / other side h v

/-- The wall test on the number k of selections of the pivot column at level p: k > p on the
upper wall and k ≤ p on the lower wall. A shift history whose pivot count fails the test has
a zero factor at the pivot site and level p (`pivot_zero`). Applied at level h to the count
of another column, the same test decides whether the site factor at level h is the forced
factor (`site_allowed`). -/
def allowed (side : Side) (p k : ℕ) : Prop :=
  match side with
  | upper => p < k
  | lower => k ≤ p

/-- The wall test is decidable. -/
instance (side : Side) (p k : ℕ) : Decidable (allowed side p k) := by
  unfold allowed
  cases side <;> infer_instance

/-- Let k and a be the numbers of selections of the pivot column j and of another column l,
so that the walk of l is at a − k. The level h is crossed when a − k < h − p on the upper wall
and when a − k > h − p on the lower wall. -/
def crossed (side : Side) (p h k a : ℕ) : Prop :=
  match side with
  | upper => p + a < h + k
  | lower => h + k < p + a

/-- Whether a level is crossed is decidable. -/
instance (side : Side) (p h k a : ℕ) : Decidable (crossed side p h k a) := by
  unfold crossed
  cases side <;> infer_instance

/-- The credit at level h: the quotient F_h(v)/O_h(v) if h is marked and crossed by the walk, and
1 otherwise. -/
def credit (side : Side) (p h k a : ℕ) (v : QQt) : QQt :=
  if marked side p h ∧ crossed side p h k a then ratio side h v else 1

/-- The balance of a column with count a against the pivot count k, at node product v: the
product of the credits over the levels h < s. It is the product of the quotients
F_h(v)/O_h(v) at the crossed marked levels. -/
def balance (side : Side) (s p k a : ℕ) (v : QQt) : QQt :=
  ∏ h ∈ range s, credit side p h k a v

/-- With no selections (k = a = 0) no marked level is crossed, so the balance is 1. -/
theorem balance_zero (side : Side) (s p : ℕ) (v : QQt) :
    balance side s p 0 0 v = 1 := by
  apply prod_eq_one
  intro h _
  unfold credit
  rw [ite_eq_right]
  cases side <;> simp [marked, crossed]

/-- If a ≤ s, the cleared box factor at capacity s, shift a and node product v is the product of
the site factors φ_h(a, v) over h < s. -/
theorem clearedBox_eq_prod_site {s a : ℕ} (ha : a ≤ s) (v : QQt) :
    clearedBox s a v = ∏ h ∈ range s, site a h v := by
  rw [← prod_range_mul_prod_Ico (fun h => site a h v) ha]
  unfold clearedBox
  congr 1
  · exact prod_congr rfl fun h hh => (ite_eq_left (mem_range.mp hh)).symm
  · exact prod_congr rfl fun h hh => (ite_eq_right (not_lt.mpr (mem_Ico.mp hh).1)).symm

/-- Let p < s and let u^p m equal the wall value. If the pivot count k fails the wall test,
then the cleared box factor at capacity s, shift k and node product m is zero. On the upper wall
with k ≤ p the factor 1 − u^p m vanishes, and on the lower wall with k > p the factor
1 − u^p m/β vanishes. -/
theorem pivot_zero {side : Side} {s p k : ℕ} {m : QQt} (hp : p < s)
    (hw : u ^ p * m = target side) (hk : ¬ allowed side p k) :
    clearedBox s k m = 0 := by
  unfold clearedBox
  cases side with
  | upper =>
    apply mul_eq_zero_of_right
    refine prod_eq_zero (mem_Ico.mpr ⟨le_of_not_gt hk, hp⟩) ?_
    rw [hw, target, sub_self]
  | lower =>
    apply mul_eq_zero_of_left
    refine prod_eq_zero (mem_range.mpr (lt_of_not_ge hk)) ?_
    have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
    rw [hw, target, div_self hb, sub_self]

/-- The residual row factor at level h of a site in the pivot row outside the pivot column, where
k is the pivot count and a the count of the site's column. At an unmarked level it is the site
factor. At a marked level it is the credit if a passes the wall test at level h, and the
quotient O_h(v)/O_h(v) of the other factor by itself otherwise. That quotient equals 1 unless
the other factor vanishes, where it is 0 by Lean's convention. -/
def rowRest (side : Side) (p h k a : ℕ) (v : QQt) : QQt :=
  if marked side p h then
    if allowed side h a then credit side p h k a v else other side h v / other side h v
  else site a h v

/-- At level h the site factor of a column selected a times is the forced factor if a passes
the wall test at level h, and the other factor otherwise. -/
theorem site_allowed (side : Side) (a h : ℕ) (v : QQt) :
    site a h v = if allowed side h a then forced side h v else other side h v := by
  by_cases ha : h < a
  · cases side <;> simp [site, allowed, forced, other, ha, not_le.mpr ha]
  · cases side <;> simp [site, allowed, forced, other, ha, le_of_not_gt ha]

/-- Suppose the pivot count k passes the wall test at level p. For a column with count a, the
credit times the site factor at level h equals the forced factor (or 1 at an unmarked level)
times the residual row factor. Thus the walk supplies the forced factor at a marked level
exactly when the count of the column does not. No nonvanishing hypothesis is needed. -/
theorem credit_mul_site {side : Side} {p k : ℕ} (hk : allowed side p k)
    (h a : ℕ) (v : QQt) :
    credit side p h k a v * site a h v =
      (if marked side p h then forced side h v else 1) * rowRest side p h k a v := by
  unfold rowRest
  by_cases hm : marked side p h
  · rw [ite_eq_left hm, ite_eq_left hm, site_allowed]
    by_cases ha : allowed side h a
    · rw [ite_eq_left ha, ite_eq_left ha, mul_comm]
    · have hc : crossed side p h k a := by
        cases side <;> simp only [allowed, crossed] at * <;> omega
      rw [ite_eq_right ha, ite_eq_right ha, credit, ite_eq_left ⟨hm, hc⟩, ratio]
      simp only [div_eq_mul_inv]
      ac_rfl
  · simp [hm, credit]

variable {n : ℕ}

/-- The potential Θ(a) of a shift vector a at a wall with pivot column j and pivot sink node Z:
the product over the columns l ≠ j of the balance of the count a_l against the pivot count aⱼ
at the node product Z X_l. The pivot column contributes no factor. -/
def potential (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt)
    (j : Fin n) (a : Fin n → ℕ) : QQt :=
  ∏ l ∈ univ.erase j, balance side s p (a j) (a l) (Z * X l)

/-- The potential of the zero shift vector is 1. -/
theorem potential_zero (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt) (j : Fin n) :
    potential side s p X Z j 0 = 1 := by
  simp [potential, balance_zero]

/-- The window product at the pivot (i, j) and level p: the product of the forced factors
over the boxes (r, l) with r = i or l = j and over the marked levels h < s. On the upper wall
this is ∏ ∏_{h=0}^{p} (1 − u^h Z_r X_l/β) and on the lower wall ∏ ∏_{h=p}^{s−1}
(1 − u^h Z_r X_l). The pivot box is counted once. The product depends on the pivot, the level
and the nodes, and not on the word or its shift history. It is the common factor in (14) of
the note `bdd_route_walls.md`, §4 (unpushed branch `codex/bdd-circular-lattice`, commit
`b0e09dd`). -/
def windowProduct (side : Side) (s p : ℕ) (X Z : Fin n → QQt) (i j : Fin n) : QQt :=
  ∏ r, ∏ l, ∏ h ∈ range s,
    if (r = i ∨ l = j) ∧ marked side p h then forced side h (Z r * X l) else 1

/-- The terminal product T(a) at arbitrary nodes: for a shift vector a, the product over all
sink–source pairs (r, l) of the cleared box factor (`MacdonaldFlow.clearedBox`) at capacity s,
shift a_l and node product Z_r X_l. This is the product in (6) of
the note `bdd_triple_kernel.md`, §3 (unpushed branch `codex/bdd-circular-lattice`, commit
`f8eca6e`). -/
def terminal (s : ℕ) (X Z : Fin n → QQt) (a : Fin n → ℕ) : QQt :=
  ∏ r, ∏ l, clearedBox s (a l) (Z r * X l)

/-- The residual factor at level h of the site (r, l) after extraction of the window at the
pivot (i, j), where k is the pivot count and a the count of column l. In the pivot column it
is 1 at the marked levels and the site factor at the other levels. In the rest of the pivot
row it is the residual row factor. Outside the double star it is the site factor. -/
def residualSite (side : Side) (p h k a : ℕ) (v : QQt) (i j r l : Fin n) : QQt :=
  if l = j then
    if marked side p h then 1 else site a h v
  else if r = i then rowRest side p h k a v else site a h v

/-- The residual terminal product T'(a) of a shift vector a: zero if the pivot count aⱼ fails the
wall test at level p, and otherwise the product of the residual site factors over all
sites. It is defined without dividing by the window product. -/
def residualTerminal (side : Side) (s p : ℕ) (X Z : Fin n → QQt)
    (i j : Fin n) (a : Fin n → ℕ) : QQt :=
  if allowed side p (a j) then
    ∏ r, ∏ l, ∏ h ∈ range s, residualSite side p h (a j) (a l) (Z r * X l) i j r l
  else 0

/-- The potential written as a product over all sites (r, l, h): the factor is the credit at
the sites of the pivot row outside the pivot column, and 1 elsewhere. -/
theorem potential_eq_prod (side : Side) (s p : ℕ) (X Z : Fin n → QQt)
    (i j : Fin n) (a : Fin n → ℕ) :
    potential side s p X (Z i) j a =
      ∏ r, ∏ l, ∏ h ∈ range s,
        if r = i ∧ l ≠ j then credit side p h (a j) (a l) (Z r * X l) else 1 := by
  rw [prod_eq_single i]
  · rw [← prod_erase_mul _ _ (mem_univ j)]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, prod_const_one, mul_one]
    apply prod_congr rfl
    intro l hl
    simp [balance, (mem_erase.mp hl).1]
  · intro r _ hr
    simp [hr]
  · simp

/-- If the pivot count aⱼ passes the wall test, then at every site the potential factor times
the site factor equals the window factor times the residual factor. This includes the pivot
site, where the pivot row and column meet. -/
theorem extract_site {side : Side} {p : ℕ} {a : Fin n → ℕ} {j : Fin n}
    (hk : allowed side p (a j)) (i r l : Fin n) (h : ℕ) (v : QQt) :
    (if r = i ∧ l ≠ j then credit side p h (a j) (a l) v else 1) * site (a l) h v =
      (if (r = i ∨ l = j) ∧ marked side p h then forced side h v else 1) *
        residualSite side p h (a j) (a l) v i j r l := by
  by_cases hl : l = j
  · subst l
    by_cases hm : marked side p h
    · have ha : allowed side h (a j) := by
        cases side <;> simp only [marked, allowed] at * <;> omega
      simp [residualSite, site_allowed side, hm, ha]
    · simp [residualSite, hm]
  by_cases hr : r = i
  · simpa [hr, hl, residualSite] using credit_mul_site hk h (a l) v
  · simp [hr, hl, residualSite]

/-- Extraction of the window from the terminal product. Let p < s, let the pivot (i, j) lie
on the given wall at level p, and let a be a shift vector with every entry at most s. Then
Θ(a) T(a) = W · T'(a), where Θ is the potential, T the terminal product, W the window product
and T' the residual terminal product. If the pivot count fails the
wall test, both sides vanish by `pivot_zero`. This is the base case of the induction in
`MacdonaldFlow.Wall.shiftSum_transfer`. -/
theorem extract_terminal {side : Side} {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (a : Fin n → ℕ) (ha : ∀ l, a l ≤ s) :
    potential side s p X (Z i) j a * terminal s X Z a =
      windowProduct side s p X Z i j * residualTerminal side s p X Z i j a := by
  unfold residualTerminal
  split_ifs with hk
  · rw [potential_eq_prod, terminal, windowProduct, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [clearedBox_eq_prod_site (ha l), ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun h _ => extract_site hk i r l h _
  · have hz : terminal s X Z a = 0 := by
      apply prod_eq_zero (mem_univ i)
      exact prod_eq_zero (mem_univ j) (pivot_zero hp hw hk)
    rw [hz, mul_zero, mul_zero]

end MacdonaldFlow.Wall
