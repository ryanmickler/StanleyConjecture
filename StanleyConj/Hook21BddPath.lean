import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Basic

/-!
# The independent maxima and the exact cover interval of an even path

We prove equation (5) of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3,
for all integral demands, including negative demands. We add a pair of vertices
at the right end. This gives a discrete proof of the identity for the four
independent maxima, without differentiating the prefix recursion.
-/

namespace UnionCorr.Zeta.HookFan

/-- A nonempty even path, with the integer demands of the odd and even
vertices of each pair recorded in that order. -/
inductive Path where
  /-- Start with a single pair of adjacent vertices. -/
  | pair (x y : ℤ)
  /-- Append an odd and an even vertex to an existing path. -/
  | snoc (p : Path) (x y : ℤ)

namespace Path

/-- An attainable sum on pairwise nonadjacent vertices. Skipping a vertex
permits either choice at the next vertex. Taking it forces the next skip. -/
inductive Attains : List ℤ → ℤ → Prop where
  /-- The empty set has weight zero. -/
  | nil : Attains [] 0
  /-- Leave out the current vertex. -/
  | skip {r : List ℤ} {s : ℤ} (x : ℤ) : Attains r s → Attains (x :: r) s
  /-- Take the current vertex and leave out its neighbour, if present. -/
  | take {r : List ℤ} {s : ℤ} (x : ℤ) : Attains r.tail s → Attains (x :: r) (x + s)

/-- Maximum weight of an independent set on the list of demands, allowing
the empty set. -/
def optimum : List ℤ → ℤ
  | [] => 0
  | x :: r => max (optimum r) (x + optimum r.tail)
termination_by r => r.length
decreasing_by all_goals simp <;> omega

/-- Each independent set gives a lower bound on the computed maximum. -/
theorem Attains.le_optimum {r : List ℤ} {s : ℤ} (h : Attains r s) : s ≤ optimum r := by
  induction h with
  | nil => rw [optimum]
  | skip _ _ ih => rw [optimum]; exact ih.trans (le_max_left _ _)
  | take _ _ ih => rw [optimum]; exact (add_le_add_right ih _).trans (le_max_right _ _)

/-- The prefix recursion computes an attained value, even for negative demands. -/
theorem optimum_attained (r : List ℤ) : Attains r (optimum r) := by
  induction r using optimum.induct with
  | case1 => rw [optimum]; exact .nil
  | case2 x r ih it =>
    rw [optimum]
    rcases le_total (optimum r) (x + optimum r.tail) with hl | hr
    · rw [max_eq_right hl]
      exact .take x it
    · rw [max_eq_left hr]
      exact .skip x ih

/-- Demands listed from right to left so that appending a pair adds two
entries at the front. -/
def vertices : Path → List ℤ
  | .pair x y => [y, x]
  | .snoc p x y => y :: x :: p.vertices

/-- Demands after deleting the left endpoint, again in reverse order. -/
def deleteLeft : Path → List ℤ
  | .pair _ y => [y]
  | .snoc p x y => y :: x :: p.deleteLeft

/-- The four independent maxima, the parity sums and the endpoints of the
interval of possible starting edge multiplicities. -/
structure Data where
  /-- Independent maximum on the whole path. -/
  T : ℤ
  /-- Maximum after omitting the leftmost vertex. -/
  L : ℤ
  /-- Maximum after omitting the rightmost vertex. -/
  R : ℤ
  /-- Maximum after omitting both endpoints. -/
  LR : ℤ
  /-- Sum of demands at odd vertices. -/
  U : ℤ
  /-- Sum of demands at even vertices. -/
  V : ℤ
  /-- Maximum even alternating prefix sum, including the empty prefix. -/
  lo : ℤ
  /-- Minimum odd alternating prefix sum. -/
  hi : ℤ

/-- A single pair has alternating prefix sums `0, x, x-y`. -/
def initial (x y : ℤ) : Data :=
  ⟨max (max 0 x) y, max 0 y, max 0 x, 0, x, y, max 0 (x - y), x⟩

/-- Extend each of the four maxima by two vertices. The new odd prefix
sum is `U-V+x` and the even one is `U-V+x-y`. -/
def Data.extend (d : Data) (x y : ℤ) : Data :=
  ⟨max (max d.T (x + d.R)) (y + d.T), max (max d.L (x + d.LR)) (y + d.L),
    max d.T (x + d.R), max d.L (x + d.LR), d.U + x, d.V + y,
    max d.lo (d.U - d.V + x - y), min d.hi (d.U - d.V + x)⟩

/-- Path data obtained by successively appending pairs. -/
def data : Path → Data
  | .pair x y => initial x y
  | .snoc p x y => p.data.extend x y

/-- The four entries of the recursion are precisely the four independent
maxima in the path identity. -/
theorem data_optima (p : Path) :
    p.data.T = optimum p.vertices ∧ p.data.L = optimum p.deleteLeft ∧
    p.data.R = optimum p.vertices.tail ∧ p.data.LR = optimum p.deleteLeft.tail := by
  induction p with
  | pair x y => simp [data, initial, vertices, deleteLeft, optimum]
  | snoc p x y ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only [data, Data.extend, vertices, deleteLeft, List.tail_cons, optimum, h₁, h₂, h₃, h₄,
      and_self]

/-- Equation (5), together with the two alternating-set lower bounds.
The excesses `a` and `c` in the note are `L-V` and `R-U`, respectively. -/
def Data.identities (d : Data) : Prop :=
  d.V ≤ d.L ∧ d.U ≤ d.R ∧
    (d.lo ≤ d.hi ↔ d.L = d.V ∧ d.R = d.U) ∧
    (d.lo ≤ d.hi → d.T = d.V + d.lo) ∧
    d.L + d.R - d.T - d.LR = max (d.hi - d.lo) 0

/-- Once the interval is empty it stays empty. In this case the two
pairs of endpoint maxima differ by a common additive constant. -/
private theorem extend_empty (d : Data) (h : d.identities) (he : d.hi < d.lo) (x y : ℤ) :
    (d.extend x y).identities := by
  obtain ⟨hl, hr, hc, _, hg⟩ := h
  have hn : ¬ (d.L = d.V ∧ d.R = d.U) := mt hc.mpr (not_le.mpr he)
  rw [max_eq_right (by omega)] at hg
  have hu : max d.T (x + d.R) = max d.L (x + d.LR) + (d.T - d.L) := by omega
  have hv : max (max d.T (x + d.R)) (y + d.T) =
      max (max d.L (x + d.LR)) (y + d.L) + (d.T - d.L) := by omega
  unfold Data.identities Data.extend
  dsimp only
  refine ⟨by omega, by omega, ?_, by omega, ?_⟩
  · omega
  · omega

/-- If the interval is nonempty, its upper endpoint determines `T_LR`.
Substitution into the two-vertex recursion proves (5) at the next pair,
including the case where that addition makes the interval empty. -/
private theorem extend_nonempty (d : Data) (h : d.identities) (he : d.lo ≤ d.hi) (x y : ℤ) :
    (d.extend x y).identities := by
  obtain ⟨_, _, hc, ht, hg⟩ := h
  obtain ⟨hl, hr⟩ := hc.mp he
  have hT := ht he
  rw [max_eq_left (by omega)] at hg
  have hLR : d.LR = d.U - d.hi := by omega
  simp only [Data.identities, Data.extend, hl, hr, hT, hLR]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Equation (5) for every nonempty even path and all integer demands.
The endpoint difference is the length of the exact cover interval when
it exists and is zero otherwise. -/
theorem identities (p : Path) : p.data.identities := by
  induction p with
  | pair x y =>
    simp only [data, initial, Data.identities]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> omega
  | snoc p x y ih =>
    rw [data]
    rcases lt_or_ge p.data.hi p.data.lo with he | he
    · exact extend_empty p.data ih he x y
    · exact extend_nonempty p.data ih he x y

/-- An exact cover with first edge multiplicity `z`, last edge multiplicity
`w` and total size `s`. Each pair of vertices adds two nonnegative
multiplicities. The two incident sums must equal the prescribed demands. -/
inductive Cover : Path → ℤ → ℤ → ℤ → Prop where
  /-- Three edges cover the first two vertices. -/
  | pair {x y z a w : ℤ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hw : 0 ≤ w)
      (hx : z + a = x) (hy : a + w = y) : Cover (.pair x y) z w (z + a + w)
  /-- Extend the previous cover using its last edge as the new incoming edge. -/
  | snoc {p : Path} {x y z v a w s : ℤ} (h : Cover p z v s)
      (ha : 0 ≤ a) (hw : 0 ≤ w) (hx : v + a = x) (hy : a + w = y) :
      Cover (.snoc p x y) z w (s + a + w)

/-- The exact covers are parametrized by the integral interval `lo ≤ z ≤ hi`.
The final edge and the total size are uniquely determined by `z`. -/
theorem cover_iff (p : Path) (z w s : ℤ) :
    Cover p z w s ↔ p.data.lo ≤ z ∧ z ≤ p.data.hi ∧
      w = z - p.data.U + p.data.V ∧ s = p.data.V + z := by
  induction p generalizing w s with
  | pair x y =>
    simp only [data, initial]
    constructor
    · intro h
      cases h with
      | pair hz ha hw hx hy => omega
    · rintro ⟨hl, hu, hw, hs⟩
      rw [show s = z + (x - z) + w by omega]
      exact .pair (by omega) (by omega) (by omega) (by omega) (by omega)
  | snoc p x y ih =>
    simp only [data, Data.extend]
    constructor
    · intro h
      cases h with
      | snoc h ha hw hx hy =>
        have := (ih _ _).mp h
        omega
    · rintro ⟨hl, hu, hw, hs⟩
      let v := z - p.data.U + p.data.V
      have h : Cover p z v (p.data.V + z) := (ih _ _).mpr ⟨by omega, by omega, rfl, rfl⟩
      rw [show s = p.data.V + z + (x - v) + w by omega]
      exact .snoc h (by omega) (by omega) (by omega) (by omega)

/-- The number of pairs of demands, equal to the first cost of the pivot. -/
def pairs : Path → ℕ
  | .pair _ _ => 1
  | .snoc p _ _ => p.pairs + 1

/-- Remove `j` copies of the all-ones demand vector. -/
def shift (j : ℤ) : Path → Path
  | .pair x y => .pair (x - j) (y - j)
  | .snoc p x y => .snoc (shift j p) (x - j) (y - j)

/-- Subtracting a constant from every demand fixes the even alternating sums
and subtracts that constant from every odd one. Each parity sum decreases
by the number of pairs times the shift. -/
theorem shift_data (p : Path) (j : ℤ) :
    (shift j p).data.lo = p.data.lo ∧ (shift j p).data.hi = p.data.hi - j ∧
    (shift j p).data.U = p.data.U - p.pairs * j ∧
    (shift j p).data.V = p.data.V - p.pairs * j := by
  induction p with
  | pair x y =>
    simp only [shift, data, initial, pairs, Nat.cast_one, one_mul, and_true]
    rw [show x - j - (y - j) = x - y by omega]
  | snoc p x y ih =>
    simp only [shift, data, Data.extend, pairs, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

/-- The pivot correction uses precisely the shifts `1,…,g`. The cover at
the least parameter has cost `T-mj`, which becomes `T` after adding back
`j` pivots at cost `m` each. -/
theorem pivot_cover_iff (p : Path) (j : ℤ) (hj : 0 < j) :
    (∃ w, Cover (shift j p) p.data.lo w (p.data.T - p.pairs * j)) ↔
      j ≤ max (p.data.hi - p.data.lo) 0 := by
  obtain ⟨hl, hh, _, hv⟩ := shift_data p j
  have ht := (identities p).2.2.2.1
  constructor
  · rintro ⟨w, hw⟩
    have := (cover_iff _ _ _ _).mp hw
    omega
  · intro hg
    refine ⟨p.data.lo - (shift j p).data.U + (shift j p).data.V, (cover_iff _ _ _ _).mpr ?_⟩
    have := ht (by omega)
    omega

/-- Adding a vertex on the left gives two choices. In the second, the
previous leftmost vertex must be omitted. The same formula holds after
deleting the rightmost vertex. -/
theorem add_left (p : Path) (l : ℤ) :
    optimum (p.vertices ++ [l]) = max p.data.T (l + p.data.L) ∧
    optimum (p.vertices ++ [l]).tail = max p.data.R (l + p.data.LR) := by
  induction p with
  | pair x y =>
    simp only [vertices, data, initial, List.cons_append, List.nil_append, List.tail_cons, List.tail_nil, optimum, add_zero]
    omega
  | snoc p x y ih =>
    obtain ⟨h, h'⟩ := ih
    simp only [vertices, data, Data.extend, List.cons_append, List.tail_cons, optimum, h, h']
    constructor <;> omega

/-- Excess over the even set when the left endpoint is omitted. -/
def Data.a (d : Data) := d.L - d.V

/-- Excess over the odd set when the right endpoint is omitted. -/
def Data.c (d : Data) := d.R - d.U

/-- The larger of the two excesses. -/
def Data.e (d : Data) := max d.a d.c

/-- The nonnegative length of the interval of exact covers. -/
def Data.g (d : Data) := max (d.hi - d.lo) 0

/-- The four endpoint choices for a common demand total `δ`, with decrements
`i,j` at the new left and right vertices, respectively. -/
def Data.M (d : Data) (δ i j : ℤ) : ℤ :=
  max (max d.T (δ + d.a - i)) (max (δ + d.c - j) (2 * δ + d.a + d.c - d.T - d.g - i - j))

/-- The four-term maximum computes the independent maximum on the full
path. The expression for the term taking both endpoints uses (5). -/
theorem full_optimum (p : Path) (δ i j : ℤ) :
    optimum ((δ - p.data.U - j) :: (p.vertices ++ [δ - p.data.V - i])) =
      p.data.M δ i j := by
  obtain ⟨h, h'⟩ := add_left p (δ - p.data.V - i)
  rw [optimum, h, h']
  have hg := (identities p).2.2.2.2
  unfold Data.M Data.a Data.c Data.g
  omega

/-- The first range of (8). All four maxima are constant up to `T-e`. -/
theorem endpoint_initial (p : Path) (δ : ℤ) (h : δ ≤ p.data.T - p.data.e)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) : p.data.M δ i j = p.data.T := by
  unfold Data.e at h
  unfold Data.M Data.g
  omega

/-- The middle range of (8). Its length is `g` and it occurs only when
the two excesses vanish. Its four maxima give the exact-cover correction. -/
theorem endpoint_middle (p : Path) (δ : ℤ) (hl : p.data.T - p.data.e < δ)
    (hh : δ ≤ p.data.T - p.data.e + p.data.g) :
    p.data.e = 0 ∧ p.data.M δ 0 0 = δ ∧ p.data.M δ 1 0 = δ ∧
      p.data.M δ 0 1 = δ ∧ p.data.M δ 1 1 = δ - 1 := by
  have hg : 0 < p.data.g := by omega
  unfold Data.g at hg
  obtain ⟨ha, hc⟩ := (identities p).2.2.1.mp (by omega)
  have h₁ : p.data.a = 0 := sub_eq_zero.mpr ha
  have h₂ : p.data.c = 0 := sub_eq_zero.mpr hc
  have he : p.data.e = 0 := by rw [Data.e, h₁, h₂, max_self]
  rw [he] at hl hh
  refine ⟨he, ?_, ?_, ?_, ?_⟩ <;> simp only [Data.M, h₁, h₂] <;> omega

/-- Above the middle range, lowering one of the endpoint demands by one
lowers both corresponding maxima by one. Thus the mixed difference (8)
cancels in pairs. -/
theorem endpoint_final (p : Path) (δ : ℤ) (hh : p.data.T - p.data.e + p.data.g < δ) :
    (p.data.M δ 0 0 = 1 + p.data.M δ 1 0 ∧ p.data.M δ 0 1 = 1 + p.data.M δ 1 1) ∨
    (p.data.M δ 0 0 = 1 + p.data.M δ 0 1 ∧ p.data.M δ 1 0 = 1 + p.data.M δ 1 1) := by
  have hg : 0 ≤ p.data.g := le_max_right _ _
  unfold Data.e at hh
  rcases le_total p.data.c p.data.a with h | h
  · left
    rw [max_eq_left h] at hh
    unfold Data.M
    constructor <;> omega
  · right
    rw [max_eq_right h] at hh
    unfold Data.M
    constructor <;> omega

/-- The edge monomial `D` uses every even edge once. Removing those edges
subtracts one from each demand and removes `m+1` edges. A residual exact
cover exists precisely for the middle totals `T+1,…,T+g`. -/
theorem even_edges_iff (p : Path) (δ : ℤ) :
    (∃ z w, Cover (shift 1 p) z w (δ - (p.pairs + 1 : ℤ))) ↔
      p.data.T < δ ∧ δ ≤ p.data.T + p.data.g := by
  obtain ⟨hl, hh, _, hv⟩ := shift_data p 1
  rw [mul_one] at hv
  have ht := (identities p).2.2.2.1
  unfold Data.g
  constructor
  · rintro ⟨z, w, hw⟩
    have := (cover_iff _ _ _ _).mp hw
    have hT := ht (by omega)
    omega
  · rintro ⟨hp, hq⟩
    have hT := ht (by omega)
    let z := δ - p.data.V - 1
    refine ⟨z, z - (shift 1 p).data.U + (shift 1 p).data.V, (cover_iff _ _ _ _).mpr ?_⟩
    omega

/-- The gap and the endpoint excess never contribute simultaneously. -/
theorem excess_eq_zero_of_gap (p : Path) (h : 0 < p.data.g) : p.data.e = 0 := by
  unfold Data.g at h
  obtain ⟨hl, hr⟩ := (identities p).2.2.1.mp (by omega)
  rw [Data.e, Data.a, Data.c, hl, hr, sub_self, sub_self, max_self]

end Path

end UnionCorr.Zeta.HookFan
