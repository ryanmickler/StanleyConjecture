import StanleyConj.GenKTTFlip

/-!
# Adapted bases for flag restriction

This is the block calculation in §4, “Injection and the common summand”, of
`notes/geometric_ktt/horn_separation.md`. Let `D : FlagSplit T U V`. We call `U` and `V` the two
child systems, and say that a child system is square if it has a `FlagOrder`. A row frame is
adapted to `D` if the rows assigned to `U` have zero components in the second coordinate block.
The rows assigned to `V` may have any components in the first block.

When both child systems are square, these components of the rows of `V` do not affect the
determinant or the transversality test. An adapted frame therefore has the same tests as the
direct sum of its two diagonal frames. `GenKTTAdapted` uses this to replace arbitrary row bases by
a direct sum, as needed for the injectivity of (8).

The vectors in `Frames` are rows. A common change of ambient coordinates multiplies all three
frames on the right by the same matrix. A change of the ordered lists multiplies each frame on the
left by its own matrix. It preserves transversality if each new row uses only rows satisfying all
the tests of the row which it replaces (`CompatibleRows`).
-/

noncomputable section

open Matrix

namespace UnionCorr.KTT

open StanleySmooth.Horn.Flags

variable {ι α β κ : Type} {T : Pattern ι κ} {U : Pattern α κ} {V : Pattern β κ}

namespace FlagSplit

variable (D : FlagSplit T U V)

/-- Interleave two frames as in `join`, after adding to the vectors of the second frame arbitrary
components in the first coordinate block. These components are the rows of `R`. -/
def joinLower (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) : Frames ι :=
  fun s => (fromBlocks (F s) 0 (R s) (H s)).submatrix (D.rows s).symm D.coord.symm

/-- For `R = 0` this is the direct sum `join`. -/
theorem joinLower_zero (F : Frames α) (H : Frames β) :
    D.joinLower F H 0 = D.join F H := rfl

variable [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The interleaved frames are bases exactly when both diagonal frames are bases, for every
`R`. -/
theorem joinLower_bases_iff (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) :
    Bases (D.joinLower F H R) ↔ Bases F ∧ Bases H := by
  have he (s : Side) : (D.joinLower F H R s).det ≠ 0 ↔
      (F s).det ≠ 0 ∧ (H s).det ≠ 0 := by
    rw [joinLower, ← det_submatrix_equiv_self D.coord, submatrix_submatrix]
    have h : D.coord.symm ∘ D.coord = id := funext fun i => D.coord.symm_apply_apply i
    rw [h, show (D.rows s).symm ∘ D.coord =
      ⇑(D.coord.trans (D.rows s).symm) from rfl, det_permute, det_fromBlocks_zero₁₂,
      mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right (Int.cast_ne_zero.mpr (Units.ne_zero _))]
  simp only [Bases, he, forall_and]

variable [Fintype κ] [DecidableEq κ]

/-- For the numbering `D.order u v` the coefficient matrix is block lower triangular. Only its
lower-left block involves `R`, so the determinant is the product of the two smaller determinants
at the same column frame. -/
theorem flagDet_joinLower_order (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) (G : Frames κ) :
    flagDet (D.order u v) (D.joinLower F H R) G = flagDet u F G * flagDet v H G := by
  let C : Matrix (β × κ) (α × κ) ℂ := Matrix.of fun i j =>
    R (v i).val.1 (v i).val.2.1 j.1 * G (v i).val.1 (v i).val.2.2 j.2
  unfold flagDet
  rw [← det_submatrix_equiv_self D.coordinates, submatrix_submatrix,
    ← det_fromBlocks_zero₁₂ _ C _]
  congr 1
  ext i j
  have h (p) : D.order u v (D.coordinates p) = D.equationEquiv ((u.sumCongr v) p) := by
    simp [order]
  simp only [submatrix_apply, Function.comp_apply, h, coeffs, of_apply]
  cases i <;> cases j <;> simp [equationEquiv, coordinates, joinLower, C]

/-- For arbitrary numberings of the equations, the determinant of an adapted frame is the product
of the two smaller determinants times `D.sign t u v`. This is the sign of the direct sum in (8),
and it does not depend on `R`. -/
theorem flagDet_joinLower (t : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) (G : Frames κ) :
    flagDet t (D.joinLower F H R) G = D.sign t u v * (flagDet u F G * flagDet v H G) := by
  rw [← D.flagDet_joinLower_order u v F H R, flagDet, sign, flagDet, ← det_permute,
    submatrix_submatrix]
  simp [Function.comp_def]

/-- For square child systems, an adapted frame has the same determinant as the direct sum of its
diagonal frames. -/
theorem flagDet_joinLower_eq_join (t : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) (G : Frames κ) :
    flagDet t (D.joinLower F H R) G = flagDet t (D.join F H) G := by
  rw [D.flagDet_joinLower t u v, D.flagDet_join t u v]

/-- With square child systems, transversality of the adapted pair is equivalent
to transversality of both diagonal pairs. Neither frame needs to be a basis. -/
theorem transverse_joinLower_iff (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) (G : Frames κ) :
    Transverse T (D.joinLower F H R) G ↔ Transverse U F G ∧ Transverse V H G := by
  rw [← flagDet_ne_zero_iff (D.order u v), D.flagDet_joinLower_order,
    mul_ne_zero_iff, flagDet_ne_zero_iff, flagDet_ne_zero_iff]

/-- For square child systems, a direct sum is transverse to a column frame exactly when both
summands are transverse to that column frame. -/
theorem transverse_join_iff (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (G : Frames κ) :
    Transverse T (D.join F H) G ↔ Transverse U F G ∧ Transverse V H G :=
  D.transverse_joinLower_iff u v F H 0 G

/-- For square child systems, replacing `R` by zero does not change whether an adapted frame is
transverse to a given column frame. -/
theorem transverse_joinLower_iff_join (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ) (G : Frames κ) :
    Transverse T (D.joinLower F H R) G ↔ Transverse T (D.join F H) G := by
  rw [← flagDet_ne_zero_iff (D.order u v), D.flagDet_joinLower_eq_join _ u v,
    flagDet_ne_zero_iff]

end FlagSplit

/-- A triple `A` of row operations is compatible with `T` if row `k` contributes to the new row
`i` only when row `k` has all the tests of row `i`. Rows with identical tests may be mixed
freely. -/
def CompatibleRows (T : Pattern ι κ) (A : Frames ι) : Prop :=
  ∀ s i k, A s i k ≠ 0 → ∀ j, T s i j → T s k j

variable [Fintype ι] [DecidableEq ι]

/-- For a fixed test column, compatible row operations preserve the subspace
of vectors vanishing on the tested rows. An invertible operation on the whole
space is injective on this subspace and hence maps it onto itself. -/
private theorem compatible_mulVec_iff {A : Frames ι} (ha : Bases A)
    (hc : CompatibleRows T A) (s : Side) (j : κ) (x : ι → ℂ) :
    (∀ i, T s i j → (A s *ᵥ x) i = 0) ↔ ∀ i, T s i j → x i = 0 := by
  let Z : Submodule ℂ (ι → ℂ) :=
    { carrier := {z | ∀ i, T s i j → z i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro y z hy hz i hi
        rw [Pi.add_apply, hy i hi, hz i hi, add_zero]
      smul_mem' := by
        intro a y hy i hi
        rw [Pi.smul_apply, hy i hi, smul_zero] }
  have hZ : ∀ z ∈ Z, (A s).mulVecLin z ∈ Z := by
    intro z hz i hi
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : A s i k = 0
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_right _ (hz k (hc s i k h j hi))
  have hinj : Function.Injective (A s).mulVecLin :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ha s)))
  have hr : Function.Injective ((A s).mulVecLin.restrict hZ) :=
    fun _ _ he => Subtype.ext (hinj (congrArg Subtype.val he))
  refine ⟨fun hx => ?_, hZ x⟩
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hr) ⟨(A s).mulVecLin x, hx⟩
  have he : z.val = x := hinj (congrArg Subtype.val hz)
  exact he ▸ z.property

variable [Fintype κ]

/-- An invertible change `P` of the ambient row coordinates, the same on all three sides,
preserves transversality. It replaces the unknown matrix `M` by `P * M` in all three systems of
tests. -/
theorem transverse_mul_ambient_iff (T : Pattern ι κ) (F : Frames ι) (G : Frames κ)
    (P : Matrix ι ι ℂ) (hp : P.det ≠ 0) :
    Transverse T (fun s => F s * P) G ↔ Transverse T F G := by
  have hu := isUnit_iff_ne_zero.mpr hp
  have he (M : Matrix ι κ ℂ) :
      entries (fun s => F s * P) G M = entries F G (P * M) := by
    funext s
    simp only [entries, Matrix.mul_assoc]
  constructor
  · intro h M hm
    have hz : P⁻¹ * M = 0 := by
      apply h
      rw [he, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
      exact hm
    simpa only [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (fun N => P * N) hz
  · intro h M hm
    rw [he] at hm
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (fun N => P⁻¹ * N) (h (P * M) hm)

/-- Invertible changes of the ambient coordinates on both spaces preserve transversality. The
change on the column side follows by transposing the equations. -/
theorem transverse_mul_ambient_both_iff [DecidableEq κ] (T : Pattern ι κ)
    (F : Frames ι) (G : Frames κ) (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ)
    (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    Transverse T (fun s => F s * P) (fun s => G s * Q) ↔ Transverse T F G := by
  rw [transverse_mul_ambient_iff T F _ P hp]
  have he := transverse_mul_ambient_iff (swap T) G F Q hq
  exact ⟨fun h => transverse_swap (he.mp (transverse_swap h)),
    fun h => transverse_swap (he.mpr (transverse_swap h))⟩

/-- Invertible operations on the three row lists, chosen independently, preserve transversality if
they are compatible with `T`, that is, if each new row uses only rows satisfying all its tests. -/
theorem transverse_mul_rows_iff (F : Frames ι) (G : Frames κ) {A : Frames ι}
    (ha : Bases A) (hc : CompatibleRows T A) :
    Transverse T (fun s => A s * F s) G ↔ Transverse T F G := by
  have he (M : Matrix ι κ ℂ) (s : Side) (j : κ) :
      (∀ i, T s i j → entries (fun s => A s * F s) G M s i j = 0) ↔
        ∀ i, T s i j → entries F G M s i j = 0 := by
    have h : entries (fun s => A s * F s) G M s = A s * entries F G M s := by
      simp only [entries, Matrix.mul_assoc]
    rw [h]
    exact compatible_mulVec_iff ha hc s j (fun i => entries F G M s i j)
  exact ⟨fun ht M hm => ht M fun s i j => (he M s j).mpr (fun k => hm s k j) i,
    fun ht M hm => ht M fun s i j => (he M s j).mp (fun k => hm s k j) i⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- For box patterns, a row operation is compatible if each new row uses only the same row and
earlier rows in flag order. The flag order is the ordinary order on the inputs and the reversed
order on the output, since the output tests are on the complement of the diagram. -/
theorem compatibleRows_boxes_of_triangular {n w : ℕ} (u : ι ≃ Fin n) (v : κ ≃ Fin w)
    (μ ν lam : YoungDiagram) {A : Frames ι}
    (h : ∀ s i k, flagIndex s (u i) < flagIndex s (u k) → A s i k = 0) :
    CompatibleRows (boxes u v μ ν lam) A := by
  intro s i k ha j ht
  have hk : flagIndex s (u k) ≤ flagIndex s (u i) :=
    le_of_not_gt (fun hlt => ha (h s i k hlt))
  cases s with
  | left => exact μ.up_left_mem hk le_rfl ht
  | right => exact ν.up_left_mem hk le_rfl ht
  | out => exact fun hmem => ht (lam.up_left_mem (Fin.rev_le_rev.mp hk) le_rfl hmem)

/-- In the flag order of `boxes`, invertible triangular row operations preserve transversality to
every column frame. -/
theorem transverse_boxes_triangular_iff {n w : ℕ} (u : ι ≃ Fin n) (v : κ ≃ Fin w)
    (μ ν lam : YoungDiagram) (F : Frames ι) (G : Frames κ) {A : Frames ι}
    (ha : Bases A) (h : ∀ s i k, flagIndex s (u i) < flagIndex s (u k) → A s i k = 0) :
    Transverse (boxes u v μ ν lam) (fun s => A s * F s) G ↔
      Transverse (boxes u v μ ν lam) F G :=
  transverse_mul_rows_iff F G ha (compatibleRows_boxes_of_triangular u v μ ν lam h)

namespace FlagSplit

variable (D : FlagSplit T U V)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- If the rows of `F` assigned to the first summand have zero components in the second coordinate
block, then `F` has the form `joinLower L H R`. The three matrices are the remaining blocks of
`F`. -/
theorem exists_joinLower_of_zero_upperRight (F : Frames ι)
    (hz : ∀ s i j, F s (D.rows s (.inl i)) (D.coord (.inr j)) = 0) :
    ∃ (L : Frames α) (H : Frames β) (R : Side → Matrix β α ℂ), D.joinLower L H R = F := by
  refine ⟨fun s => (F s).submatrix (D.rows s ∘ Sum.inl) (D.coord ∘ Sum.inl),
    fun s => (F s).submatrix (D.rows s ∘ Sum.inr) (D.coord ∘ Sum.inr),
    fun s => (F s).submatrix (D.rows s ∘ Sum.inr) (D.coord ∘ Sum.inl), ?_⟩
  funext s
  ext i j
  obtain ⟨i, rfl⟩ := (D.rows s).surjective i
  obtain ⟨j, rfl⟩ := D.coord.surjective j
  cases i <;> cases j <;> simp [joinLower, hz]

variable [DecidableEq κ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Suppose the rows of `F` assigned to the first summand have zero components in the second
coordinate block, and both child systems are square. Then there are bases `L` and `H` of the two
summands whose direct sum is transverse to the same triples `G` of column bases as `F`. -/
theorem exists_join_of_zero_upperRight (u : FlagOrder U) (v : FlagOrder V)
    (F : FlagBases ι)
    (hz : ∀ s i j, F.val s (D.rows s (.inl i)) (D.coord (.inr j)) = 0) :
    ∃ L : FlagBases α, ∃ H : FlagBases β, ∀ G : FlagBases κ,
      Transverse T (D.join L.val H.val) G.val ↔ Transverse T F.val G.val := by
  obtain ⟨L, H, R, he⟩ := D.exists_joinLower_of_zero_upperRight F.val hz
  have hb := (D.joinLower_bases_iff L H R).mp (he.symm ▸ F.property)
  refine ⟨⟨L, hb.1⟩, ⟨H, hb.2⟩, fun G => ?_⟩
  rw [← he]
  exact (D.transverse_joinLower_iff_join u v L H R G.val).symm

/-- The choice of adapted bases in the proof that (8) is injective. Suppose an invertible change
`P` of the ambient coordinates and compatible invertible row operations `A` make the second
coordinate block zero on the rows assigned to the first summand. If both child systems are square,
there are bases `L` and `H` whose direct sum is transverse to the same triples `G` of column bases
as `F`. The existence of `A` and `P` is a hypothesis. `GenKTTAdapted` constructs them from an
incidence plane. -/
theorem exists_join_of_adapted (u : FlagOrder U) (v : FlagOrder V)
    (F : FlagBases ι) (A : Frames ι) (P : Matrix ι ι ℂ)
    (ha : Bases A) (hc : CompatibleRows T A) (hp : P.det ≠ 0)
    (hz : ∀ s i j, (A s * F.val s * P) (D.rows s (.inl i)) (D.coord (.inr j)) = 0) :
    ∃ L : FlagBases α, ∃ H : FlagBases β, ∀ G : FlagBases κ,
      Transverse T (D.join L.val H.val) G.val ↔ Transverse T F.val G.val := by
  have hb : Bases (fun s => A s * F.val s * P) := by
    intro s
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (ha s) (F.property s)) hp
  obtain ⟨L, H, he⟩ := D.exists_join_of_zero_upperRight u v ⟨_, hb⟩ hz
  refine ⟨L, H, fun G => (he G).trans ?_⟩
  exact (transverse_mul_ambient_iff T (fun s => A s * F.val s) G.val P hp).trans
    (transverse_mul_rows_iff F.val G.val ha hc)

end FlagSplit

end UnionCorr.KTT
