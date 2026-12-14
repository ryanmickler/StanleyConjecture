import StanleyConj.MacdonaldPairingWalls

/-!
# The two walls at the physical nodes of a triple

This module determines which lattice boxes and levels lie on a wall when the nodes are the
physical nodes of a triple, and proves that the window product is then nonzero. It applies
the general wall factorization of `MacdonaldFlowWalls` to the cleared numerator of a triple.

**Physical nodes.** Fix partitions ν and λ. The growing columns of λ/ν are the columns in
which λ has more cells than ν. Index them 0, …, n − 1 in increasing order, and let bⱼ be the
zero-based physical column of the j-th one (`MacdonaldFlow.column`). Write Lⱼ for the length of
column bⱼ of λ, Vⱼ for the length of column bⱼ of ν, and hⱼ := Lⱼ − Vⱼ for its height
(`MacdonaldFlow.height`). The physical nodes are

  Xⱼ := t^{Lⱼ} / q^{bⱼ},  Zᵢ := q^{bᵢ+1} / t^{Vᵢ+1}

(`MacdonaldFlow.Xnode` and `MacdonaldFlow.Znode`), so that u^p Zᵢ Xⱼ = q^{bᵢ+1−bⱼ} t^{Lⱼ−Vᵢ−1−p}
with u := t⁻¹ and β := q/t. The upper wall of level p at the box (i, j) is u^p Zᵢ Xⱼ = 1 and
the lower wall is u^p Zᵢ Xⱼ = β. At the physical nodes each is a condition on the diagrams,
since a monomial q^a t^b equals 1 in ℚ(q, t) only when a = b = 0. The capacity s is the length
μ'₂ of the second column of the first input μ.

**Main results.**

* `MacdonaldFlow.Wall.physical_upper_iff`: the box (i, j) lies on the upper wall of level p
  exactly when bⱼ = bᵢ + 1 and Lⱼ = Vᵢ + p + 1. For ν ⊆ λ this says that the skew columns bᵢ
  and bᵢ + 1 of λ/ν share exactly p + 1 rows.
* `MacdonaldFlow.Wall.physical_lower_iff`: the box (i, j) lies on the lower wall of level p
  exactly when i = j and p = hⱼ.
* `MacdonaldFlow.Wall.excessOverlap_iff_upper`: the excess overlap condition
  `MacdonaldFlow.ExcessOverlap ν λ s`, which is ν'_b + s < λ'_{b+1} for some b and for ν ⊆ λ
  says that two adjacent columns of λ/ν share more than s rows, holds exactly when some box
  lies on an upper wall of a level p ≥ s. Such factors belong to the endpoint correction and
  not to the window of a level p < s.
* `MacdonaldFlow.Wall.physical_window_ne`: on either wall at the physical nodes the window
  product is nonzero. A zero factor would place a box of the double star on the opposite wall
  at a level that the heights exclude. In particular the configuration of
  `MacdonaldFlow.Wall.paired_vanishing` does not occur at the physical nodes.
* `MacdonaldFlow.Wall.physical_residual`: dividing the operator numerator by the window product
  at the physical nodes gives the residual, for every coefficient function.

The endpoint factor Eₛ and the residual are not asserted to be nonzero. All results are
proved in Lean without hypotheses on ν and λ beyond those stated.

**Sources.** The specialization of (14) in §4 of the note *Wall factorization on a single
route triangulation*, `bdd_route_walls.md`, at the column nodes of (3) in §2 of the note
*A lattice sum for every integral Macdonald pairing*, `bdd_triple_kernel.md`. Both notes are on
the unpushed branch `codex/bdd-circular-lattice` (commits `b0e09dd` and `f8eca6e`). On this
branch the subsection "The finite operator and the physical nodes" of §3, "Wall restrictions",
in `notes/inprogress/macdonald_flow_polytope/construction_record.md` records these results.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

variable {ν lam : YoungDiagram} {i j : Fin (growingColumns ν lam)} {p : ℕ}

/-- At the physical nodes the box (i, j) lies on the upper wall u^p Zᵢ Xⱼ = 1 if and only if the
physical column of j is one to the right of that of i and Lⱼ = Vᵢ + p + 1, where Lⱼ is the
length of column bⱼ of λ and Vᵢ the length of column bᵢ of ν. For ν ⊆ λ this says that
the skew columns bᵢ and bᵢ + 1 share exactly p + 1 rows. The condition uses physical column
positions, which can differ from the ranks i and j when there are columns between growing
columns. -/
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

/-- At the physical nodes the box (i, j) lies on the lower wall u^p Zᵢ Xⱼ = β if and only if i = j
and p is the height hⱼ of growing column j. Equality of the exponents of q forces i = j, and
equality of the exponents of t then fixes the level. The wall has a level below the capacity s
only if hⱼ < s. -/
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

/-- Excess overlap at capacity s, the condition ν'_b + s < λ'_{b+1} for some column b, holds if
and only if some box (i, j) of growing columns lies on the upper wall of some level p ≥ s at the
physical nodes. These levels lie outside the window of any level p < s. Their
factors occur in the endpoint correction, which makes Eₛ vanish by
`MacdonaldFlow.endpointFactor_eq_zero_iff`. -/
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

/-- If the box (i, j) lies on the upper wall of level p at the physical nodes, then p is less than
both heights hᵢ and hⱼ. -/
theorem upper_lt_heights (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = 1) :
    p < height ν lam i ∧ p < height ν lam j := by
  obtain ⟨hq,ht⟩ := physical_upper_iff.mp hw
  have h : column ν lam i ≤ column ν lam j := by omega
  have hν := ν.colLen_anti _ _ h
  have hl := lam.colLen_anti _ _ h
  unfold height
  omega

/-- If the box (i, j) lies on the upper or the lower wall of level p at the physical nodes, then
for every capacity s the window product is nonzero. On the upper wall a vanishing factor
would put a box of the double star on a lower wall of level h ≤ p, and
`MacdonaldFlow.Wall.physical_lower_iff` with `upper_lt_heights` excludes this. On the lower
wall a vanishing factor would put a box of the double star on an upper wall of level
h ≥ p = hⱼ, which `upper_lt_heights` excludes. The endpoint factor and the residual can vanish
independently. This gives the division in
`MacdonaldFlow.Wall.clearedNumerator_div_windowProduct`. -/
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

/-- Let p < s and let the box (i, j) lie on the upper or the lower wall of level p at the physical
nodes. For every R and every coefficient function c, the operator numerator divided by the
window product equals the residual. The division is exact by `physical_window_ne` and needs
no genericity hypothesis or limit. -/
theorem physical_residual {side : Side} {s : ℕ} (hp : p < s)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side)
    (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c (Xnode ν lam) (Znode ν lam) /
      windowProduct side s p (Xnode ν lam) (Znode ν lam) i j =
        residual side R s p c (Xnode ν lam) (Znode ν lam) i j := by
  rw [numerator_factorization hp hw, mul_div_cancel_left₀ _ (physical_window_ne hw s)]

end MacdonaldFlow.Wall
