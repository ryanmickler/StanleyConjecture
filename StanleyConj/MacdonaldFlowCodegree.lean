import StanleyConj.MacdonaldFlowStrictCuts

/-!
# The codegree of the flow polytope

This module determines, for every k, whether the dilate k·𝒫_{n,R,s} of the flow polytope of
`MacdonaldFlowPolytope` has an integer point satisfying every inequality of its cut description
strictly, and it computes the least such k.

## The strict inequalities

By `MacdonaldFlow.mem_polytope_iff_cuts`, a real forward vector x lies in 𝒫_{n,R,s} exactly when
x ≥ 0, x ≤ 1 on the direct edges, x is conserved at the intermediate vertices, and

  ∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x) ≤ s · |A| · (n − |B|)

for every set A of sinks and every set B of sources. The cuts (∅, ∅) and (all sinks, all
sources) read 0 ≤ 0 on conserved vectors. An integer forward vector z is a **strict interior
point** of k·𝒫_{n,R,s} (`MacdonaldFlow.IsStrictInteriorPoint k z`) if z is conserved and
satisfies every other inequality of k·𝒫_{n,R,s} strictly. For integers this means

* z_e ≥ 1 on every forward edge and z_d ≤ k − 1 on every direct edge;
* ∑_{i ∈ A} r_i(z) − ∑_{j ∈ B} c_j(z) ≤ k·s·|A|·(n − |B|) − 1 for every (A, B) other than
  (∅, ∅) and (all sinks, all sources).

## Main results

Put m(n, R) := R + ⌈⌊R²/2⌋ / n⌉ (`MacdonaldFlow.codegreeLoad`).

* `MacdonaldFlow.exists_isStrictInteriorPoint_iff`: for n, R, s ≥ 1 and every natural number k,
  a strict interior point of k·𝒫_{n,R,s} exists if and only if k ≥ 2 and
  m(n, R) + 1 ≤ (k − 1)·s·n.
* `MacdonaldFlow.isLeast_codegree`: the least such k is 1 + ⌈(m(n, R) + 1)/(s·n)⌉
  (`MacdonaldFlow.codegree`).

The strict interior points are stated by the strict inequalities, not through the relative
interior of k·𝒫_{n,R,s} as a subset of ℝ^N. `MacdonaldFlowRelativeInterior` proves that for k ≥ 1
they are the integer points of the relative interior
(`MacdonaldFlow.isStrictInteriorPoint_iff_mem_intrinsicInterior`). So the least k above is the
codegree of 𝒫_{n,R,s} in the usual sense, the least k ≥ 1 for which the relative interior of
k·𝒫_{n,R,s} has a lattice point (`MacdonaldFlow.isLeast_codegree_intrinsicInterior`).

## Proof

**Necessity** (`MacdonaldFlow.le_of_isStrictInteriorPoint`). A direct edge has 1 ≤ z_d ≤ k − 1,
so k ≥ 2. The cut (all sinks, all sources but j) gives c_j ≤ k·s·n − 1, and source j has n·s
direct edges of value at least 1, so source j sends at most (k − 1)·s·n − 1 to the
intermediate vertices. Internal edges only go forward. Summing the balance conditions at the
first h := ⌊R/2⌋ intermediate vertices shows that they receive at least n·h + 2h(R − h) from
the sources, and every later vertex receives at least n. So the sources send at least
n·R + 2h(R − h) = n·R + ⌊R²/2⌋ in total (`MacdonaldFlow.source_total_ge`), and some source sends
at least m(n, R).

**Sufficiency** (`MacdonaldFlow.isStrictInteriorPoint_interiorPoint`). The vector
`MacdonaldFlow.interiorPoint` has value 1 on every internal and direct edge. The intermediate
vertex t (numbered from zero) receives n + 2(R − 2t − 1)⁺ from the sources and sends
n + 2(2t + 1 − R)⁺ to the sinks, which balances the 2t internal edges entering t and the
2(R − 1 − t) leaving it. The extra units on each side number ⌊R²/2⌋ in total; they are dealt
to the sources (and to the sinks) in turn, so each source and each sink receives
R + ⌊⌊R²/2⌋/n⌋ or one more from the intermediate vertices. With e := ⌊R²/2⌋ mod n, exactly the
sources and sinks with index below e receive one more. The table
(r_i + c_j)/n − (∑_i r_i)/n² has these margins, and each of its entries lies strictly between
0 and k·s when m(n, R) + 1 ≤ (k − 1)·s·n, so every nontrivial cut is strict
(`MacdonaldFlow.cutValue_lt_of_table`).

## Sources

These results, their proofs and the formula for the codegree are ours, found on 18 December
2026 from the codegrees recorded in
`notes/inprogress/macdonald_flow_polytope/ehrhart_conjectures.md`, §2, on the branch
`copilot/flow-polytope-ehrhart` (commit `07f28f4`). The note
`notes/flow_polytope/facets_and_codegree.md` gives the argument and the exact checks of
`checks/check_flow_facets_codegree.py`.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

/-! ### The load and the codegree -/

/-- The load m(n, R) := R + ⌈⌊R²/2⌋ / n⌉, the least possible maximum, over the sources, of the
total that a source sends to the intermediate vertices when every forward edge has value at
least 1. The ceiling is written (a + n − 1)/n in natural-number division. -/
def codegreeLoad (n R : ℕ) : ℕ := R + (R * R / 2 + n - 1) / n

/-- The least k for which k·𝒫_{n,R,s} has a strict interior point: 1 + ⌈(m(n, R) + 1)/(s·n)⌉,
written 1 + (m(n, R) + s·n)/(s·n) in natural-number division. -/
def codegree (n R s : ℕ) : ℕ := 1 + (codegreeLoad n R + s * n) / (s * n)

/-- An integer forward vector z is a strict interior point of k·𝒫_{n,R,s} if z is conserved at
the intermediate vertices, z_e ≥ 1 on every forward edge, z_d ≤ k − 1 on every direct edge, and
∑_{i ∈ A} r_i(z) − ∑_{j ∈ B} c_j(z) ≤ k·s·|A|·(n − |B|) − 1 for every set A of sinks and every
set B of sources other than (∅, ∅) and (all sinks, all sources). For an integer vector these
are the inequalities of the cut description of k·𝒫_{n,R,s} (`MacdonaldFlow.mem_polytope_iff_cuts`)
taken strictly, apart from the two cuts that read 0 ≤ 0. -/
def IsStrictInteriorPoint (k : ℕ) (z : Forward n R s → ℤ) : Prop :=
  (∀ e, 1 ≤ z e) ∧ (∀ j i a, z (direct j i a) ≤ (k : ℤ) - 1) ∧ Conserved (intVec z) ∧
    ∀ A B : Finset (Fin n), ¬(A = ∅ ∧ B = ∅) → ¬(A = univ ∧ B = univ) →
      cutValue (intVec z) A B ≤ (k : ℝ) * s * A.card * (n - B.card) - 1

/-! ### Arithmetic -/

/-- ⌊R²/2⌋ = 2h(R − h) for h := ⌊R/2⌋. -/
theorem half_square_eq (R : ℕ) : R * R / 2 = 2 * (R / 2) * (R - R / 2) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' R
  · rw [show 2 * h / 2 = h by omega, show 2 * h - h = h by omega,
      show 2 * h * (2 * h) = 4 * (h * h) by ring, show 2 * h * h = 2 * (h * h) by ring]
    generalize h * h = q
    omega
  · rw [show (2 * h + 1) / 2 = h by omega, show 2 * h + 1 - h = h + 1 by omega,
      show (2 * h + 1) * (2 * h + 1) = 4 * (h * h) + 4 * h + 1 by ring,
      show 2 * h * (h + 1) = 2 * (h * h) + 2 * h by ring]
    generalize h * h = q
    omega

/-- If E ≤ Q·n with n ≥ 1, then ⌈E/n⌉ ≤ Q. -/
theorem ceilDiv_le {E n Q : ℕ} (hn : 0 < n) (h : E ≤ Q * n) : (E + n - 1) / n ≤ Q := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn, Nat.succ_mul]
  omega

/-- ⌊E/n⌋ + [n ∤ E] ≤ ⌈E/n⌉ for n ≥ 1. -/
theorem le_ceilDiv {E n : ℕ} (hn : 0 < n) :
    E / n + (if E % n = 0 then 0 else 1) ≤ (E + n - 1) / n := by
  rw [Nat.le_div_iff_mul_le hn]
  have h := Nat.div_add_mod' E n
  split_ifs with he
  · rw [add_zero]
    omega
  · rw [add_mul, one_mul]
    omega

/-- A real number that is the value at z of a cut lies within 1 of any integer above it: if the
cut value of an integer vector is below an integer c, it is at most c − 1. -/
theorem cutValue_intVec_le_sub_one {z : Forward n R s → ℤ} {A B : Finset (Fin n)} {c : ℤ}
    (h : cutValue (intVec z) A B < c) : cutValue (intVec z) A B ≤ c - 1 := by
  have hv : cutValue (intVec z) A B =
      ((∑ i ∈ A, ∑ e with (graph n R s).dst (.inl e) = .inr (.inr i), z e -
        ∑ j ∈ B, ∑ e with (graph n R s).src (.inl e) = .inl j, z e : ℤ) : ℝ) := by
    simp [cutValue, sinkMargin, sourceMargin, inflow, outflow, intVec]
  rw [hv] at h ⊢
  have h' := Int.cast_lt.mp h
  exact_mod_cast Int.le_sub_one_of_lt h'

/-! ### Necessity -/

/-- Let x be a conserved forward vector with every value at least 1, and R ≥ 1. Then the sources
send at least n·R + ⌊R²/2⌋ to the intermediate vertices. The proof sums the balance conditions at
the first h := ⌊R/2⌋ intermediate vertices: these receive at least n·h + 2h(R − h) from the
sources, because n boundary edges to the sinks and 2(R − h) internal edges to later vertices
leave each of them, while every later vertex receives at least n from the sources. -/
theorem source_total_ge {x : Forward n R s → ℝ} (hx : Conserved x) (h1 : ∀ e, 1 ≤ x e)
    (hR : 1 ≤ R) : (n : ℝ) * R + ((R * R / 2 : ℕ) : ℝ) ≤ ∑ j, ∑ t, x (.inl (j, t)) := by
  set c : Fin R := ⟨R / 2, by omega⟩ with hc
  set φ : Fin R → ℝ := fun u => if u < c then 1 else 0 with hφ
  have hφ0 (u : Fin R) : 0 ≤ φ u := by simp only [hφ]; split_ifs <;> norm_num
  have hφ1 (u : Fin R) : 0 ≤ 1 - φ u := by simp only [hφ]; split_ifs <;> norm_num
  have hsum := hx.sum_mul φ
  have hsplit : ∑ j, ∑ t, x (.inl (j, t)) =
      ∑ j, ∑ t, x (.inl (j, t)) * φ t + ∑ j, ∑ t, x (.inl (j, t)) * (1 - φ t) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hw (p : Internal R) : 0 ≤ φ p.1.1.1 - φ p.1.1.2 := by
    have hp : p.1.1.1 < p.1.1.2 := p.1.2
    simp only [hφ]
    split_ifs with h₁ h₂ h₂ <;> norm_num
    exact h₁ (hp.trans h₂)
  have hint : ∑ p : Internal R, x (.inr (.inr (.inl p))) * (φ p.1.1.1 - φ p.1.1.2) =
      ∑ p : Internal R, x (.inr (.inr (.inl p))) * φ p.1.1.1 -
        ∑ p : Internal R, x (.inr (.inr (.inl p))) * φ p.1.1.2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  have b₁ : ∑ t : Fin R, ∑ _i : Fin n, φ t ≤ ∑ t, ∑ i, x (.inr (.inl (t, i))) * φ t :=
    sum_le_sum fun t _ => sum_le_sum fun i _ => le_mul_of_one_le_left (hφ0 t) (h1 _)
  have b₂ : ∑ p : Internal R, (φ p.1.1.1 - φ p.1.1.2) ≤
      ∑ p : Internal R, x (.inr (.inr (.inl p))) * (φ p.1.1.1 - φ p.1.1.2) :=
    sum_le_sum fun p _ => le_mul_of_one_le_left (hw p) (h1 _)
  have b₃ : ∑ _j : Fin n, ∑ t : Fin R, (1 - φ t) ≤ ∑ j, ∑ t, x (.inl (j, t)) * (1 - φ t) :=
    sum_le_sum fun j _ => sum_le_sum fun t _ => le_mul_of_one_le_left (hφ1 t) (h1 _)
  have hφsum : ∑ t, φ t = ((R / 2 : ℕ) : ℝ) := by
    simp only [hφ]
    rw [sum_boole, filter_gt_eq_Iio, Fin.card_Iio]
  have hφsum' : ∑ t, (1 - φ t) = ((R - R / 2 : ℕ) : ℝ) := by
    rw [sum_sub_distrib, hφsum, Nat.cast_sub (Nat.div_le_self R 2)]
    simp
  have c₁ : ∑ t : Fin R, ∑ _i : Fin n, φ t = n * ((R / 2 : ℕ) : ℝ) := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, hφsum]
  have c₃ : ∑ _j : Fin n, ∑ t : Fin R, (1 - φ t) = n * ((R - R / 2 : ℕ) : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hφsum']
  have key (a b : Fin R) :
      (if a < b then 2 • (φ a - φ b) else 0) = 2 * (φ a * (1 - φ b)) := by
    simp only [hφ, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases hab : a < b <;> by_cases hac : a < c <;> by_cases hbc : b < c <;>
      simp only [hab, hac, hbc, ite_true, ite_false] <;> norm_num
    · exact hac (hab.trans hbc)
    · exact hbc ((not_lt.mp hab).trans_lt hac)
  have c₂ : ∑ p : Internal R, (φ p.1.1.1 - φ p.1.1.2) =
      2 * ((R / 2 : ℕ) : ℝ) * ((R - R / 2 : ℕ) : ℝ) := by
    rw [sum_internal (fun a b => φ a - φ b)]
    simp only [key]
    rw [← hφsum, ← hφsum', mul_assoc, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]
  have hhalf : ((R * R / 2 : ℕ) : ℝ) = 2 * ((R / 2 : ℕ) : ℝ) * ((R - R / 2 : ℕ) : ℝ) := by
    rw [half_square_eq R]
    push_cast
    ring
  have hR' : (R : ℝ) = ((R / 2 : ℕ) : ℝ) + ((R - R / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self R 2)]
    ring
  rw [hsplit, hhalf]
  nlinarith [hsum, hint, b₁, b₂, b₃, c₁, c₂, c₃, hR']

/-- If k·𝒫_{n,R,s} has a strict interior point and n, R, s ≥ 1, then k ≥ 2 and
m(n, R) + 1 ≤ (k − 1)·s·n. A direct edge has 1 ≤ z_d ≤ k − 1. The cut (all sinks, all sources
but j) bounds the total sent by source j to the intermediate vertices by (k − 1)·s·n − 1, and
by `MacdonaldFlow.source_total_ge` some source sends at least m(n, R). -/
theorem le_of_isStrictInteriorPoint (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) {k : ℕ}
    {z : Forward n R s → ℤ} (hz : IsStrictInteriorPoint k z) :
    2 ≤ k ∧ codegreeLoad n R + 1 ≤ (k - 1) * s * n := by
  obtain ⟨hpos, hcap, hcons, hcut⟩ := hz
  have hk : 2 ≤ k := by
    have h₁ := hpos (direct ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hs⟩)
    have h₂ := hcap ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hs⟩
    omega
  refine ⟨hk, ?_⟩
  have hx1 (e : Forward n R s) : (1 : ℝ) ≤ intVec z e := by
    simp only [intVec]
    exact_mod_cast hpos e
  -- The total that source j sends to the intermediate vertices.
  have hsrc (j : Fin n) :
      ∑ t, intVec z (.inl (j, t)) ≤ (k : ℝ) * s * n - 1 - n * s := by
    have hne : ¬((univ : Finset (Fin n)) = ∅ ∧ univ.erase j = ∅) := fun h =>
      (univ_nonempty_iff.mpr ⟨j⟩).ne_empty h.1
    have hnu : ¬((univ : Finset (Fin n)) = univ ∧ univ.erase j = univ) := fun h =>
      notMem_erase j univ (by rw [h.2]; exact mem_univ j)
    have hc := hcut univ (univ.erase j) hne hnu
    have hval : cutValue (intVec z) univ (univ.erase j) = sourceMargin (intVec z) j := by
      rw [cutValue, sum_margins _ hcons, ← add_sum_erase univ (sourceMargin (intVec z)) (mem_univ j)]
      ring
    have hcard : (((univ : Finset (Fin n)).erase j).card : ℝ) = n - 1 := by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.cast_sub hn]
      simp
    rw [hval, hcard, card_univ, Fintype.card_fin, sub_sub_cancel, mul_one,
      sourceMargin_eq] at hc
    have hdir : (n : ℝ) * s ≤ ∑ i, ∑ a, intVec z (direct j i a) := by
      calc (n : ℝ) * s = ∑ _i : Fin n, ∑ _a : Fin s, (1 : ℝ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun a _ => hx1 _
    linarith
  have htot := source_total_ge hcons hx1 hR
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le (s := univ) ⟨⟨0, hn⟩, mem_univ _⟩
    (f := fun _ => ∑ j, ∑ t, intVec z (.inl (j, t)))
    (g := fun j => (n : ℝ) * ∑ t, intVec z (.inl (j, t)))
    (le_of_eq (by simp [← mul_sum]))
  -- Pass to integers.
  set F : ℤ := ∑ t, z (.inl (j, t)) with hF
  have hFr : ∑ t, intVec z (.inl (j, t)) = (F : ℝ) := by simp [hF, intVec]
  rw [hFr] at hj
  have hsj := hsrc j
  rw [hFr] at hsj
  have h₁ : (n : ℤ) * R + ((R * R / 2 : ℕ) : ℤ) ≤ n * F := by
    have h : (((n : ℤ) * R + ((R * R / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((n * F : ℤ) : ℝ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      linarith [htot, hj]
    exact Int.cast_le.mp h
  have h₂ : F ≤ (k : ℤ) * s * n - 1 - n * s := by
    have h : (F : ℝ) ≤ (((k : ℤ) * s * n - 1 - n * s : ℤ) : ℝ) := by
      push_cast
      linarith [hsj]
    exact Int.cast_le.mp h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hQ : 0 ≤ F - R := by
    by_contra hneg
    have : (n : ℤ) * (F - R) < 0 := mul_neg_of_pos_of_neg hn' (lt_of_not_ge hneg)
    have : (0 : ℤ) ≤ ((R * R / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hle : (R * R / 2 + n - 1) / n ≤ (F - R).toNat := by
    apply ceilDiv_le hn
    have : ((R * R / 2 : ℕ) : ℤ) ≤ ((F - R).toNat : ℤ) * n := by
      rw [Int.toNat_of_nonneg hQ]
      nlinarith
    exact_mod_cast this
  have hfin : (F - R).toNat + R + 1 ≤ (k - 1) * s * n := by
    have h3 : (((F - R).toNat + R + 1 : ℕ) : ℤ) ≤ (((k - 1) * s * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show 1 ≤ k by omega), Int.toNat_of_nonneg hQ]
      linarith [h₂, show ((k : ℤ) - 1) * s * n = k * s * n - n * s by ring]
    exact_mod_cast h3
  unfold codegreeLoad
  calc R + (R * R / 2 + n - 1) / n + 1 ≤ R + (F - R).toNat + 1 := by gcongr
    _ ≤ (k - 1) * s * n := by linarith [hfin]

/-! ### Sufficiency: an explicit strict interior point -/

/-- The number of integers u with a ≤ u < b and u ≡ j modulo n. -/
def residueCount (n a b j : ℕ) : ℕ := ∑ u ∈ Ico a b, if u % n = j then 1 else 0

/-- The extra units 2(R − 2t − 1)⁺ that the intermediate vertex t (numbered from zero) receives
from the sources beyond one unit on each boundary edge. -/
def sourceExtra (R t : ℕ) : ℕ := 2 * (R - (2 * t + 1))

/-- The extra units 2(2t + 1 − R)⁺ that the intermediate vertex t (numbered from zero) sends to
the sinks beyond one unit on each boundary edge. -/
def sinkExtra (R t : ℕ) : ℕ := 2 * (2 * t + 1 - R)

/-- The number of extra source units at the intermediate vertices before t. The extra units of
vertex t are numbered from `sourceStart R t` to `sourceStart R (t + 1) − 1`. -/
def sourceStart (R t : ℕ) : ℕ := ∑ u ∈ range t, sourceExtra R u

/-- The number of extra sink units at the intermediate vertices before t. -/
def sinkStart (R t : ℕ) : ℕ := ∑ u ∈ range t, sinkExtra R u

/-- The explicit strict interior point. It has value 1 on every internal and direct edge. The
boundary edge from source j to the intermediate vertex t has value 1 plus the number of extra
source units of t whose number is congruent to j modulo n; the boundary edge from t to sink i has
value 1 plus the number of extra sink units of t congruent to i modulo n. So the extra units are
dealt to the sources, and to the sinks, in turn. -/
def interiorPoint (n R s : ℕ) : Forward n R s → ℤ
  | .inl (j, t) => 1 + residueCount n (sourceStart R t) (sourceStart R ((t : ℕ) + 1)) j
  | .inr (.inl (t, i)) => 1 + residueCount n (sinkStart R t) (sinkStart R ((t : ℕ) + 1)) i
  | .inr (.inr _) => 1

/-- Counting residues over two consecutive intervals. -/
theorem residueCount_add {a b c j : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    residueCount n a b j + residueCount n b c j = residueCount n a c j :=
  sum_Ico_consecutive _ hab hbc

/-- Every integer has exactly one residue modulo n ≥ 1, so summing the residue counts of an
interval over the residues gives its length. -/
theorem sum_residueCount (hn : n ≠ 0) (a b : ℕ) :
    ∑ j : Fin n, residueCount n a b j = b - a := by
  unfold residueCount
  rw [Finset.sum_comm]
  have h (u : ℕ) : (∑ j : Fin n, if u % n = (j : ℕ) then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨u % n, Nat.mod_lt u (Nat.pos_of_ne_zero hn)⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  simp [h]

/-- Among 0, …, N − 1 there are ⌊N/n⌋ + [j < N mod n] integers congruent to j < n modulo n. -/
theorem residueCount_zero (hn : n ≠ 0) {j : ℕ} (hj : j < n) (N : ℕ) :
    residueCount n 0 N j = N / n + if j < N % n then 1 else 0 := by
  have h := Nat.count_modEq_card N (Nat.pos_of_ne_zero hn) j
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt hj] at h
  rw [← h, residueCount, ← range_eq_Ico, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1
  ext u
  simp [Nat.ModEq, Nat.mod_eq_of_lt hj]

/-- Counting residues over consecutive intervals [S t, S (t + 1)) for a monotone S. -/
theorem sum_residueCount_range (S : ℕ → ℕ) (hS : Monotone S) (j T : ℕ) :
    ∑ t ∈ range T, residueCount n (S t) (S (t + 1)) j = residueCount n (S 0) (S T) j := by
  induction T with
  | zero => simp [residueCount]
  | succ T ih =>
    rw [sum_range_succ, ih, residueCount_add (hS (Nat.zero_le T)) (hS (Nat.le_succ T))]

/-- The extra source units number ⌊R²/2⌋ in total. -/
theorem sum_sourceExtra (R : ℕ) : ∑ u ∈ range R, sourceExtra R u = R * R / 2 := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    match R, ih with
    | 0, _ => simp
    | 1, _ => simp [sourceExtra]
    | R + 2, ih =>
      rw [sum_range_succ']
      have h₁ : ∑ u ∈ range (R + 1), sourceExtra (R + 2) (u + 1) =
          ∑ u ∈ range (R + 1), sourceExtra R u := by
        refine sum_congr rfl fun u _ => ?_
        simp only [sourceExtra]
        omega
      rw [h₁, sum_range_succ, ih R (by omega)]
      simp only [sourceExtra]
      rw [show (R + 2) * (R + 2) = R * R + 4 * R + 4 by ring]
      generalize R * R = q
      omega

/-- The extra sink units number ⌊R²/2⌋ in total, by the reflection t ↦ R − 1 − t. -/
theorem sum_sinkExtra (R : ℕ) : ∑ u ∈ range R, sinkExtra R u = R * R / 2 := by
  rw [← sum_sourceExtra R, ← sum_range_reflect]
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.mp hu
  simp only [sinkExtra, sourceExtra]
  omega

/-- The starting positions `MacdonaldFlow.sourceStart R t` increase with t. -/
theorem sourceStart_mono (R : ℕ) : Monotone (sourceStart R) :=
  monotone_nat_of_le_succ fun t => by simp [sourceStart, sum_range_succ]

/-- The starting positions `MacdonaldFlow.sinkStart R t` increase with t. -/
theorem sinkStart_mono (R : ℕ) : Monotone (sinkStart R) :=
  monotone_nat_of_le_succ fun t => by simp [sinkStart, sum_range_succ]

/-- The intermediate vertex t receives n + 2(R − 2t − 1)⁺ from the sources. -/
theorem sum_interiorPoint_source_edges (hn : n ≠ 0) (t : Fin R) :
    ∑ j : Fin n, interiorPoint n R s (.inl (j, t)) = n + sourceExtra R t := by
  simp only [interiorPoint, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_sum, sum_residueCount hn]
  simp [sourceStart, sum_range_succ]

/-- The intermediate vertex t sends n + 2(2t + 1 − R)⁺ to the sinks. -/
theorem sum_interiorPoint_sink_edges (hn : n ≠ 0) (t : Fin R) :
    ∑ i : Fin n, interiorPoint n R s (.inr (.inl (t, i))) = n + sinkExtra R t := by
  simp only [interiorPoint, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_sum, sum_residueCount hn]
  simp [sinkStart, sum_range_succ]

/-- Source j sends R + (the number of u < ⌊R²/2⌋ with u ≡ j mod n) to the intermediate
vertices. -/
theorem sum_interiorPoint_source (j : Fin n) :
    ∑ t : Fin R, interiorPoint n R s (.inl (j, t)) = R + residueCount n 0 (R * R / 2) j := by
  simp only [interiorPoint, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun t => residueCount n (sourceStart R t) (sourceStart R (t + 1)) j) R,
    sum_residueCount_range _ (sourceStart_mono R)]
  simp [sourceStart, sum_sourceExtra]

/-- Sink i receives R + (the number of u < ⌊R²/2⌋ with u ≡ i mod n) from the intermediate
vertices. -/
theorem sum_interiorPoint_sink (i : Fin n) :
    ∑ t : Fin R, interiorPoint n R s (.inr (.inl (t, i))) =
      R + residueCount n 0 (R * R / 2) i := by
  simp only [interiorPoint, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun t => residueCount n (sinkStart R t) (sinkStart R (t + 1)) i) R,
    sum_residueCount_range _ (sinkStart_mono R)]
  simp [sinkStart, sum_sinkExtra]

/-- The explicit point is conserved: at the intermediate vertex t (numbered from zero),
n + 2(2t + 1 − R)⁺ + 2(R − 1 − t) leave and n + 2(R − 2t − 1)⁺ + 2t enter. -/
theorem conserved_interiorPoint (hn : n ≠ 0) : Conserved (intVec (interiorPoint n R s)) := by
  rw [conserved_iff]
  intro t
  have hint (q : Internal R) : intVec (interiorPoint n R s) (.inr (.inr (.inl q))) = 1 := by
    simp [intVec, interiorPoint]
  simp only [hint]
  rw [sum_boole, sum_boole, card_internal_out, card_internal_in]
  have h₁ : ∑ i, intVec (interiorPoint n R s) (.inr (.inl (t, i))) =
      ((n + sinkExtra R t : ℕ) : ℝ) := by
    simp only [intVec]
    rw [← Int.cast_sum, sum_interiorPoint_sink_edges hn]
    push_cast
    ring
  have h₂ : ∑ j, intVec (interiorPoint n R s) (.inl (j, t)) =
      ((n + sourceExtra R t : ℕ) : ℝ) := by
    simp only [intVec]
    rw [← Int.cast_sum, sum_interiorPoint_source_edges hn]
    push_cast
    ring
  rw [h₁, h₂]
  have ht := t.isLt
  have : n + sinkExtra R t + 2 * (R - 1 - t) = n + sourceExtra R t + 2 * t := by
    simp only [sinkExtra, sourceExtra]
    omega
  exact_mod_cast this

/-- The margins of the explicit point: with E := ⌊R²/2⌋, the source j has margin
R + ⌊E/n⌋ + n·s + [j < E mod n]. -/
theorem sourceMargin_interiorPoint (hn : n ≠ 0) (j : Fin n) :
    sourceMargin (intVec (interiorPoint n R s)) j =
      ((R + R * R / 2 / n + n * s : ℕ) : ℝ) + if (j : ℕ) < R * R / 2 % n then 1 else 0 := by
  rw [sourceMargin_eq]
  have h₁ : ∑ t, intVec (interiorPoint n R s) (.inl (j, t)) =
      ((R + residueCount n 0 (R * R / 2) j : ℕ) : ℝ) := by
    simp only [intVec]
    rw [← Int.cast_sum, sum_interiorPoint_source]
    push_cast
    ring
  have h₂ : ∑ i, ∑ a, intVec (interiorPoint n R s) (direct j i a) = (n : ℝ) * s := by
    simp [intVec, interiorPoint, direct]
  rw [h₁, h₂, residueCount_zero hn j.isLt]
  split_ifs <;> push_cast <;> ring

/-- The margins of the explicit point: with E := ⌊R²/2⌋, the sink i has margin
R + ⌊E/n⌋ + n·s + [i < E mod n]. -/
theorem sinkMargin_interiorPoint (hn : n ≠ 0) (i : Fin n) :
    sinkMargin (intVec (interiorPoint n R s)) i =
      ((R + R * R / 2 / n + n * s : ℕ) : ℝ) + if (i : ℕ) < R * R / 2 % n then 1 else 0 := by
  rw [sinkMargin_eq]
  have h₁ : ∑ t, intVec (interiorPoint n R s) (.inr (.inl (t, i))) =
      ((R + residueCount n 0 (R * R / 2) i : ℕ) : ℝ) := by
    simp only [intVec]
    rw [← Int.cast_sum, sum_interiorPoint_sink]
    push_cast
    ring
  have h₂ : ∑ j, ∑ a, intVec (interiorPoint n R s) (direct j i a) = (n : ℝ) * s := by
    simp [intVec, interiorPoint, direct]
  rw [h₁, h₂, residueCount_zero hn i.isLt]
  split_ifs <;> push_cast <;> ring

/-- The number of i < n with i < e is e, for e ≤ n. -/
theorem sum_indicator_lt {e : ℕ} (he : e ≤ n) :
    ∑ i : Fin n, (if (i : ℕ) < e then (1 : ℝ) else 0) = e := by
  rw [sum_boole]
  have : (univ.filter fun i : Fin n => (i : ℕ) < e) = (range e).attachFin
      (fun m hm => (mem_range.mp hm).trans_le he) := by
    ext i
    simp
  rw [this, card_attachFin, card_range]

/-- The arithmetic behind the upper bound on the table entries. Here B is the common part of the
margins, P = k·s·n, c = [n ∤ ⌊R²/2⌋], e = ⌊R²/2⌋ mod n and ρ, σ ∈ {0, 1} are the indicators
of the row and the column. -/
theorem table_entry_arith {B P e c ρ σ : ℕ} (hn : 0 < n) (hc : c = if e = 0 then 0 else 1)
    (hρ : ρ ≤ 1) (hσ : σ ≤ 1) (hρe : ρ = 1 → e ≠ 0) (hσe : σ = 1 → e ≠ 0)
    (hP : B + c + 1 ≤ P) : n * B + n * (ρ + σ) < P * n + e := by
  have h := Nat.mul_le_mul_left n hP
  rw [mul_add, mul_add, mul_one] at h
  rw [mul_comm P n]
  by_cases he : e = 0
  · have hρ0 : ρ = 0 := by by_contra h'; exact hρe (by omega) he
    have hσ0 : σ = 0 := by by_contra h'; exact hσe (by omega) he
    subst hρ0 hσ0
    simp only [he, ↓reduceIte] at hc
    subst hc
    simp only [mul_zero, add_zero] at h ⊢
    omega
  · simp only [he, ↓reduceIte] at hc
    subst hc
    have : n * (ρ + σ) ≤ n * 2 := Nat.mul_le_mul_left n (by omega)
    omega

/-- If n, R, s ≥ 1, k ≥ 2 and m(n, R) + 1 ≤ (k − 1)·s·n, then `MacdonaldFlow.interiorPoint` is a
strict interior point of k·𝒫_{n,R,s}. The margins are R + ⌊E/n⌋ + n·s plus the indicator of
an index below E mod n, with E := ⌊R²/2⌋. The table (r_i + c_j)/n − (∑_i r_i)/n² has these
margins and entries strictly between 0 and k·s, so every nontrivial cut is strict. -/
theorem isStrictInteriorPoint_interiorPoint (hn : 1 ≤ n) (hR : 1 ≤ R) {k : ℕ} (hk : 2 ≤ k)
    (hm : codegreeLoad n R + 1 ≤ (k - 1) * s * n) :
    IsStrictInteriorPoint k (interiorPoint n R s) := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨fun e => ?_, fun j i a => ?_, conserved_interiorPoint hn0, fun A B h₀ h₁ => ?_⟩
  · rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | d <;> simp [interiorPoint]
  · simp only [interiorPoint, direct]
    omega
  set x := intVec (interiorPoint n R s) with hx
  set E := R * R / 2 with hE
  set e := E % n with he
  set B₀ : ℕ := R + E / n + n * s with hB₀
  have hen : e < n := Nat.mod_lt E (by omega)
  have hr (i : Fin n) : sinkMargin x i = B₀ + if (i : ℕ) < e then 1 else 0 :=
    sinkMargin_interiorPoint hn0 i
  have hc (j : Fin n) : sourceMargin x j = B₀ + if (j : ℕ) < e then 1 else 0 :=
    sourceMargin_interiorPoint hn0 j
  have hT : ∑ i, sinkMargin x i = n * (B₀ : ℝ) + e := by
    simp only [hr, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_indicator_lt hen.le]
  set y : Fin n × Fin n → ℝ := fun p =>
    (sinkMargin x p.1 + sourceMargin x p.2) / n - (∑ i, sinkMargin x i) / n ^ 2 with hy
  have hrow : Table.row y = sinkMargin x := Table.row_additive hn0 _ _ (sum_margins x
    (conserved_interiorPoint hn0))
  have hcol : Table.col y = sourceMargin x := Table.col_additive hn0 _ _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  -- The entries of the table.
  have hentry (p : Fin n × Fin n) : 0 < y p ∧ y p < (k * s : ℕ) := by
    set ρ : ℕ := if (p.1 : ℕ) < e then 1 else 0 with hρ
    set σ : ℕ := if (p.2 : ℕ) < e then 1 else 0 with hσ
    have hyp : y p = ((n * B₀ + n * (ρ + σ) : ℕ) - (e : ℝ)) / n ^ 2 := by
      show (sinkMargin x p.1 + sourceMargin x p.2) / n - (∑ i, sinkMargin x i) / n ^ 2 = _
      rw [hT, hr, hc, hρ, hσ]
      field_simp
      split_ifs <;> push_cast <;> ring
    rw [hyp]
    have hB₁ : 1 ≤ B₀ := by
      rw [hB₀]
      exact hR.trans ((Nat.le_add_right R (E / n)).trans (Nat.le_add_right _ _))
    constructor
    · apply div_pos _ (by positivity)
      have : e < n * B₀ + n * (ρ + σ) := by
        have : n ≤ n * B₀ := Nat.le_mul_of_pos_right n hB₁
        omega
      have : (e : ℝ) < ((n * B₀ + n * (ρ + σ) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · rw [div_lt_iff₀ (by positivity)]
      have hP : B₀ + (if e = 0 then 0 else 1) + 1 ≤ k * s * n := by
        have h₁ := le_ceilDiv (E := E) (n := n) (by omega)
        unfold codegreeLoad at hm
        rw [← hE] at hm
        have h₂ : (k - 1) * s * n + s * n = k * s * n := by
          rw [← add_mul, ← Nat.succ_mul]
          congr 2
          omega
        rw [← he] at h₁
        rw [hB₀, mul_comm n s]
        omega
      have hρ1 : ρ ≤ 1 := by rw [hρ]; split_ifs <;> norm_num
      have hσ1 : σ ≤ 1 := by rw [hσ]; split_ifs <;> norm_num
      have hρe : ρ = 1 → e ≠ 0 := by
        rw [hρ]
        split_ifs with h
        · exact fun _ => Nat.pos_iff_ne_zero.mp ((Nat.zero_le _).trans_lt h)
        · intro h'
          simp at h'
      have hσe : σ = 1 → e ≠ 0 := by
        rw [hσ]
        split_ifs with h
        · exact fun _ => Nat.pos_iff_ne_zero.mp ((Nat.zero_le _).trans_lt h)
        · intro h'
          simp at h'
      have harith := table_entry_arith (n := n) (B := B₀) (P := k * s * n) (e := e)
        (c := if e = 0 then 0 else 1) (ρ := ρ) (σ := σ) (by omega) rfl hρ1 hσ1 hρe hσe hP
      have : ((n * B₀ + n * (ρ + σ) : ℕ) : ℝ) < ((k * s * n * n + e : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith [harith] : n * B₀ + n * (ρ + σ) < k * s * n * n + e)
      push_cast at this ⊢
      nlinarith
  have hlt := cutValue_lt_of_table hn0 hentry hrow hcol A B h₀ h₁
  have hc' : ((k * s : ℕ) : ℝ) * A.card * (n - B.card) =
      ((k * s * A.card * ((n : ℤ) - B.card) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hc'] at hlt
  have := cutValue_intVec_le_sub_one hlt
  push_cast at this
  linarith

/-! ### The theorem -/

/-- **The strict interior points of k·𝒫_{n,R,s}.** Let n, R, s ≥ 1 and k ∈ ℕ. An integer forward
vector z that is conserved, has z_e ≥ 1 on every forward edge and z_d ≤ k − 1 on every direct
edge, and satisfies ∑_{i ∈ A} r_i(z) − ∑_{j ∈ B} c_j(z) ≤ k·s·|A|·(n − |B|) − 1 for every
(A, B) other than (∅, ∅) and (all sinks, all sources), exists if and only if k ≥ 2 and
m(n, R) + 1 ≤ (k − 1)·s·n, where m(n, R) = R + ⌈⌊R²/2⌋/n⌉ (`MacdonaldFlow.codegreeLoad`).

The theorem concerns these strict inequalities.
`MacdonaldFlow.isStrictInteriorPoint_iff_mem_intrinsicInterior` in
`MacdonaldFlowRelativeInterior` identifies the strict interior points for k ≥ 1 with the integer
points of the relative interior of k·𝒫_{n,R,s} (`intrinsicInterior`).

*Ours, 18 December 2026*, from the codegrees recorded at commit `07f28f4` of the branch
`copilot/flow-polytope-ehrhart`; see `notes/flow_polytope/facets_and_codegree.md`. -/
theorem exists_isStrictInteriorPoint_iff (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (k : ℕ) :
    (∃ z : Forward n R s → ℤ, IsStrictInteriorPoint k z) ↔
      2 ≤ k ∧ codegreeLoad n R + 1 ≤ (k - 1) * s * n := by
  constructor
  · rintro ⟨z, hz⟩
    exact le_of_isStrictInteriorPoint hn hR hs hz
  · rintro ⟨hk, hm⟩
    exact ⟨_, isStrictInteriorPoint_interiorPoint hn hR hk hm⟩

/-- **The least dilate with a strict interior point.** For n, R, s ≥ 1, the least k such that
k·𝒫_{n,R,s} has a strict interior point (`MacdonaldFlow.IsStrictInteriorPoint`) is
1 + ⌈(m(n, R) + 1)/(s·n)⌉ (`MacdonaldFlow.codegree`), with m(n, R) = R + ⌈⌊R²/2⌋/n⌉. For example
it is 3 for (n, R, s) = (1, 1, 1), 6 for (1, 2, 1), 2 for (3, 1, 1) and 14 for (1, 4, 1).

*Ours, 18 December 2026*; see `MacdonaldFlow.exists_isStrictInteriorPoint_iff`. -/
theorem isLeast_codegree (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    IsLeast {k : ℕ | ∃ z : Forward n R s → ℤ, IsStrictInteriorPoint k z} (codegree n R s) := by
  have hsn : 0 < s * n := Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, fun k hk => ?_⟩
  · show ∃ z, IsStrictInteriorPoint (codegree n R s) z
    rw [exists_isStrictInteriorPoint_iff hn hR hs]
    unfold codegree
    generalize codegreeLoad n R = m
    have hceil : m + 1 ≤ (m + s * n) / (s * n) * (s * n) := by
      have h := Nat.div_add_mod' (m + s * n) (s * n)
      have := Nat.mod_lt (m + s * n) hsn
      omega
    have hone : 1 ≤ (m + s * n) / (s * n) := by
      rw [Nat.le_div_iff_mul_le hsn]
      omega
    refine ⟨by omega, ?_⟩
    rw [show 1 + (m + s * n) / (s * n) - 1 = (m + s * n) / (s * n) by omega]
    calc m + 1 ≤ (m + s * n) / (s * n) * (s * n) := hceil
      _ = (m + s * n) / (s * n) * s * n := by ring
  · have hk' : 2 ≤ k ∧ codegreeLoad n R + 1 ≤ (k - 1) * s * n :=
      (exists_isStrictInteriorPoint_iff hn hR hs k).mp hk
    unfold codegree
    generalize codegreeLoad n R = m at hk'
    obtain ⟨hk2, hkm⟩ := hk'
    have h := ceilDiv_le (E := m + 1) (Q := k - 1) hsn (by rw [← mul_assoc]; exact hkm)
    rw [show m + 1 + s * n - 1 = m + s * n by omega] at h
    omega

end MacdonaldFlow
