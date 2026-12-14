import StanleyConj.MacdonaldFlowEndpoint

/-!
# The two restrictions of a cleared Macdonald word at any level

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §4, (11)–(14).
We work with the existing finite shift operators. At level p, the upper
wall forces the pivot column to be selected more than p times. The lower
wall forces at most p selections. For a second column l the difference
of its selection count and the pivot count is a walk. We record which
levels of the common row this walk supplies, before clearing denominators.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

/-- Choice of wall at sink i, source j and level p. For u = t⁻¹ and
β = q/t, the upper wall is u^p Zᵢ Xⱼ = 1 and the lower wall is
u^p Zᵢ Xⱼ = β. The level is zero-based. A restriction of the
finite cleared product uses p < s. -/
inductive Side
  | upper
  | lower
deriving DecidableEq

open Side

/-- The prescribed value of the shifted pivot on each wall. -/
def target : Side → QQt
  | upper => 1
  | lower => beta

/-- Indices h of the forced window levels. On the upper wall take h ≤ p,
and on the lower wall take p ≤ h. In `windowProduct` the independent
bound h < s keeps exactly the available levels. The pivot level p
belongs to both choices. -/
def marked (side : Side) (p h : ℕ) : Prop :=
  match side with
  | upper => h ≤ p
  | lower => p ≤ h

instance (side : Side) (p h : ℕ) : Decidable (marked side p h) := by
  unfold marked
  cases side <;> infer_instance

/-- The level-h factor of a box when its column is selected a times. -/
def site (a h : ℕ) (v : QQt) : QQt :=
  if h < a then 1 - u ^ h * v / beta else 1 - u ^ h * v

/-- The linear factor forced on the pivot row and column. -/
def forced (side : Side) (h : ℕ) (v : QQt) : QQt :=
  match side with
  | upper => 1 - u ^ h * v / beta
  | lower => 1 - u ^ h * v

/-- The other linear factor at the same site. -/
def other (side : Side) (h : ℕ) (v : QQt) : QQt :=
  match side with
  | upper => 1 - u ^ h * v
  | lower => 1 - u ^ h * v / beta

/-- The wall factor divided by the other factor at one site. -/
def ratio (side : Side) (h : ℕ) (v : QQt) : QQt :=
  forced side h v / other side h v

/-- Admissible number k of shifts of the pivot column at the terminal
state. At an upper wall a nonzero term needs k > p, so the vanishing
ordinary factor is replaced by the normalized one. At a lower wall it
needs k ≤ p, so the vanishing normalized factor is absent. -/
def allowed (side : Side) (p k : ℕ) : Prop :=
  match side with
  | upper => p < k
  | lower => k ≤ p

instance (side : Side) (p k : ℕ) : Decidable (allowed side p k) := by
  unfold allowed
  cases side <;> infer_instance

/-- The level h is past the edge crossed by the pivot and column l.
Here k and a count selections of the pivot and of l, respectively. -/
def crossed (side : Side) (p h k a : ℕ) : Prop :=
  match side with
  | upper => p + a < h + k
  | lower => h + k < p + a

instance (side : Side) (p h k a : ℕ) : Decidable (crossed side p h k a) := by
  unfold crossed
  cases side <;> infer_instance

/-- A marked level contributes its ratio while the walk is past it. -/
def credit (side : Side) (p h k a : ℕ) (v : QQt) : QQt :=
  if marked side p h ∧ crossed side p h k a then ratio side h v else 1

/-- Product of the currently available ratios for a column in the pivot row. -/
def balance (side : Side) (s p k a : ℕ) (v : QQt) : QQt :=
  ∏ h ∈ range s, credit side p h k a v

/-- The walk has not crossed any marked level at its initial state. -/
theorem balance_zero (side : Side) (s p : ℕ) (v : QQt) :
    balance side s p 0 0 v = 1 := by
  apply prod_eq_one
  intro h _
  unfold credit
  rw [ite_eq_right]
  cases side <;> simp [marked, crossed]

/-- Split the terminal box into its s individual factors. -/
theorem clearedBox_eq_prod_site {s a : ℕ} (ha : a ≤ s) (v : QQt) :
    clearedBox s a v = ∏ h ∈ range s, site a h v := by
  rw [← prod_range_mul_prod_Ico (fun h => site a h v) ha]
  unfold clearedBox
  congr 1
  · exact prod_congr rfl fun h hh => (ite_eq_left (mem_range.mp hh)).symm
  · exact prod_congr rfl fun h hh => (ite_eq_right (not_lt.mpr (mem_Ico.mp hh).1)).symm

/-- A rejected pivot count gives a zero factor at the wall level itself. -/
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

/-- The residual factor on the pivot row. If the terminal count does not
supply a marked factor, the walk does. The quotient x/x equals one at
generic nodes and retains Lean's zero-denominator convention elsewhere. -/
def rowRest (side : Side) (p h k a : ℕ) (v : QQt) : QQt :=
  if marked side p h then
    if allowed side h a then credit side p h k a v else other side h v / other side h v
  else site a h v

/-- At a marked site the terminal column count supplies the forced factor
exactly when it passes the wall test at that site. -/
theorem site_allowed (side : Side) (a h : ℕ) (v : QQt) :
    site a h v = if allowed side h a then forced side h v else other side h v := by
  by_cases ha : h < a
  · cases side <;> simp [site, allowed, forced, other, ha, not_le.mpr ha]
  · cases side <;> simp [site, allowed, forced, other, ha, le_of_not_gt ha]

/-- The walk supplies exactly the missing factors of the pivot row.
No nonvanishing hypothesis on the other nodes is required. -/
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

/-- The potential of a state is the product of the available ratios in
the pivot row. The pivot column itself supplies its factors directly. -/
def potential (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt)
    (j : Fin n) (a : Fin n → ℕ) : QQt :=
  ∏ l ∈ univ.erase j, balance side s p (a j) (a l) (Z * X l)

/-- Before any shift the potential is one. -/
theorem potential_zero (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt) (j : Fin n) :
    potential side s p X Z j 0 = 1 := by
  simp [potential, balance_zero]

/-- The common window in `b0e09dd:notes/bdd_route_walls.md`, §4, (14).
Take the union of pivot row i and pivot column j, counting their
intersection once. For a site with node product v, the upper wall
contributes `1 − u^h v/β` for 0 ≤ h ≤ p. The lower wall contributes
`1 − u^h v` for p ≤ h < s. These factors depend on the pivot and the
nodes but are independent of the word and its shift history. -/
def windowProduct (side : Side) (s p : ℕ) (X Z : Fin n → QQt) (i j : Fin n) : QQt :=
  ∏ r, ∏ l, ∏ h ∈ range s,
    if (r = i ∨ l = j) ∧ marked side p h then forced side h (Z r * X l) else 1

/-- The terminal product of (6) of the triple kernel note at free nodes. -/
def terminal (s : ℕ) (X Z : Fin n → QQt) (a : Fin n → ℕ) : QQt :=
  ∏ r, ∏ l, clearedBox s (a l) (Z r * X l)

/-- In the pivot column remove the marked levels. Elsewhere in the
pivot row use the walk rule. All off-window factors stay unchanged. -/
def residualSite (side : Side) (p h k a : ℕ) (v : QQt) (i j r l : Fin n) : QQt :=
  if l = j then
    if marked side p h then 1 else site a h v
  else if r = i then rowRest side p h k a v else site a h v

/-- The terminal product after extracting the common window. First
check the number of selections of the pivot column against `allowed`.
For an allowed state remove the marked factors in that column,
use the walk correction in the rest of the pivot row and leave
off-window sites unchanged. This expression is defined without
dividing by the full window product. -/
def residualTerminal (side : Side) (s p : ℕ) (X Z : Fin n → QQt)
    (i j : Fin n) (a : Fin n → ℕ) : QQt :=
  if allowed side p (a j) then
    ∏ r, ∏ l, ∏ h ∈ range s, residualSite side p h (a j) (a l) (Z r * X l) i j r l
  else 0

/-- Expand the potential over the same array of sites as the terminal product. -/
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

/-- Sitewise extraction of the window, including the intersection
of its row and column. -/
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

/-- The terminal potential extracts the same double-star product from
every history at this wall, including histories whose pivot factor is zero. -/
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
