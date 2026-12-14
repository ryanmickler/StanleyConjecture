import StanleyConj.MacdonaldPairingWalls

/-!
# Recognizing the two walls on physical diagrams

We specialize *Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §4, (14), at the column nodes of
*A lattice sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §2, (3).
The two independent parameter exponents identify the possible pivots.
A common lattice row or column cannot contain a physical upper wall
and a physical lower wall in the order required for paired vanishing.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

variable {ν lam : YoungDiagram} {i j : Fin (growingColumns ν lam)} {p : ℕ}

/-- At the physical nodes the upper wall u^p Zᵢ Xⱼ = 1 occurs precisely
when source j is one physical column to the right of sink i and the
output height there exceeds the initial height at i by p+1.
For ν ⊆ λ this says that the skew columns overlap in p+1 rows.
The column indices are physical positions, even if the list of
growing columns has gaps. -/
theorem physical_upper_iff :
    u ^ p * (Znode ν lam i * Xnode ν lam j) = 1 ↔
      column ν lam j = column ν lam i + 1 ∧
      lam.colLen (column ν lam j) = ν.colLen (column ν lam i) + p + 1 := by
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_mul_cancel₀ (u ^ p * _) hb, normalized_node]
  unfold beta
  rw [div_eq_mul_inv, mul_mul_mul_comm]
  rw [← zpow_add_one₀ macQ_ne_zero, ← zpow_sub_one₀ macT_ne_zero]
  constructor
  · intro h
    by_contra h'
    exact MacPieri.qt_zpow_ne_one (by omega) h
  · rintro ⟨hq,ht⟩
    rw [show (column ν lam i : ℤ) - column ν lam j + 1 = 0 by omega,
      show (lam.colLen (column ν lam j) : ℤ) - ν.colLen (column ν lam i) - p - 1 = 0 by omega]
    simp

/-- The lower wall u^p Zᵢ Xⱼ = β at the physical nodes requires i = j
and p equal to the number of new cells in that column. Equality of
the q exponents forces the diagonal, and equality of the t exponents
then fixes the level. It lies inside the finite window only if the
column grows by fewer than s cells. -/
theorem physical_lower_iff :
    u ^ p * (Znode ν lam i * Xnode ν lam j) = beta ↔
      i = j ∧ p = height ν lam j := by
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_eq_one_iff_eq hb, normalized_node]
  have hg := column_grows ν lam j
  constructor
  · intro h
    have he : i = j := (column ν lam).injective (by
      by_contra hn
      exact MacPieri.qt_zpow_ne_one (Or.inl (sub_ne_zero.mpr (by exact_mod_cast hn))) h)
    subst i
    refine ⟨rfl, ?_⟩
    unfold height
    by_contra hn
    exact MacPieri.qt_zpow_ne_one (Or.inr (by omega)) h
  · rintro ⟨rfl,rfl⟩
    rw [sub_self, zpow_zero, one_mul]
    unfold height
    rw [show (lam.colLen (column ν lam i) : ℤ) - ν.colLen (column ν lam i) -
      ↑(lam.colLen (column ν lam i) - ν.colLen (column ν lam i)) = 0 by omega, zpow_zero]

/-- The excess-overlap obstruction is precisely an upper wall at or
beyond the capacity. Such a factor occurs in the endpoint correction
instead of the finite operator window. -/
theorem excessOverlap_iff_upper {s : ℕ} :
    ExcessOverlap ν lam s ↔ ∃ (i j : Fin (growingColumns ν lam)) (p : ℕ),
      s ≤ p ∧ u ^ p * (Znode ν lam i * Xnode ν lam j) = 1 := by
  constructor
  · rintro ⟨b,hb⟩
    have hν := ν.colLen_anti b (b+1) (by omega)
    have hl := lam.colLen_anti b (b+1) (by omega)
    obtain ⟨i,hi⟩ := exists_column (ν := ν) (lam := lam) (b := b) (by omega)
    obtain ⟨j,hj⟩ := exists_column (ν := ν) (lam := lam) (b := b+1) (by omega)
    refine ⟨i, j, lam.colLen (b+1) - ν.colLen b - 1, by omega, physical_upper_iff.mpr ?_⟩
    rw [hi, hj]
    omega
  · rintro ⟨i,j,p,hp,hw⟩
    obtain ⟨hq,ht⟩ := physical_upper_iff.mp hw
    refine ⟨column ν lam i, ?_⟩
    rw [← hq, ht]
    omega

/-- At an upper wall the level lies strictly below both physical heights. -/
theorem upper_lt_heights (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = 1) :
    p < height ν lam i ∧ p < height ν lam j := by
  obtain ⟨hq,ht⟩ := physical_upper_iff.mp hw
  have h : column ν lam i ≤ column ν lam j := by omega
  have hν := ν.colLen_anti _ _ h
  have hl := lam.colLen_anti _ _ h
  unfold height
  omega

/-- At a physical pivot on either wall every forced factor in
`windowProduct` is nonzero. A zero would require the opposite
wall in the same row or column in an order excluded by the height
bounds. The endpoint factor and residual sum can each vanish
independently of this test. This proves the division step in
`clearedNumerator_div_windowProduct`. -/
theorem physical_window_ne {side : Side}
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) (s : ℕ) :
    windowProduct side s p (Xnode ν lam) (Znode ν lam) i j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro r _
  apply prod_ne_zero_iff.mpr
  intro l _
  apply prod_ne_zero_iff.mpr
  intro h _
  split
  · next he =>
    obtain ⟨he,hm⟩ := he
    cases side with
    | upper =>
      have hh := upper_lt_heights hw
      change h ≤ p at hm
      change 1 - _ / beta ≠ 0
      intro hz
      have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
      obtain ⟨hr,ht⟩ := physical_lower_iff.mp ((div_eq_one_iff_eq hb).mp (sub_eq_zero.mp hz).symm)
      rcases he with rfl | rfl <;> subst r <;> omega
    | lower =>
      obtain ⟨rfl,ht⟩ := physical_lower_iff.mp hw
      change p ≤ h at hm
      change 1 - _ ≠ 0
      intro hz
      have hh := upper_lt_heights (sub_eq_zero.mp hz).symm
      rcases he with rfl | rfl <;> omega
  · exact one_ne_zero

/-- Division by the known window recovers the residual operator sum at
the physical nodes without a genericity hypothesis or a limit. -/
theorem physical_residual {side : Side} {s : ℕ} (hp : p < s)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side)
    (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c (Xnode ν lam) (Znode ν lam) /
      windowProduct side s p (Xnode ν lam) (Znode ν lam) i j =
        residual side R s p c (Xnode ν lam) (Znode ν lam) i j := by
  rw [numerator_factorization hp hw, mul_div_cancel_left₀ _ (physical_window_ne hw s)]

end MacdonaldFlow.Wall
