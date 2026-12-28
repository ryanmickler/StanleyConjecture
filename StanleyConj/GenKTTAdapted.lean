import StanleyConj.GenKTTFlagBlock

/-!
# Adapting the row flags to an incidence plane

Let `D : FlagSplit T U V`, and let `W` be a subspace whose dimension is the number of rows of `U`.
Suppose that on each of the three sides `W` has jumps at the rows assigned to `U`. We prove that
the given row bases can be replaced by a direct sum of bases of the two summands without changing
any transversality test. This is the choice of adapted bases in
`notes/geometric_ktt/horn_separation.md`, §4, which is used for (7) and (8).

A flag has a jump at a row if adjoining that row to the earlier ones strictly increases the
dimension of the intersection of their span with `W` (`FlagJump`). At a jump, adding a combination
of earlier rows moves the row into `W` (`FlagJump.exists_correction`). These corrections give an
independent row operation on each side. A single change of ambient coordinates, common to the
three sides, then sends `W` to the first coordinate block. For box patterns the order of the rows
is reversed on the output side.

The existence of a subspace with the required jumps is a hypothesis in this module.
`GenKTTFlagAllocation` derives it from a cited theorem of Fulton.
-/

noncomputable section

open Matrix Module

namespace UnionCorr.KTT

open StanleySmooth.Horn.Flags

variable {ι α β κ : Type} {T : Pattern ι κ} {U : Pattern α κ} {V : Pattern β κ}
  {n : ℕ} [Fintype ι] [DecidableEq ι]

namespace FlagSplit

variable (D : FlagSplit T U V) [Fintype α] [Fintype β]

/-- If `dim W` is the number of rows of the first summand, there is an invertible matrix `P` which
maps `W` onto the first coordinate block. Thus `x` lies in `W` exactly when `x ᵥ* P` has zero
second block. The proof extends coordinates on `W` to the ambient space and uses coordinates on
the quotient for the second block. Vectors are rows, so matrices act on the right. -/
theorem exists_ambient_matrix (W : Submodule ℂ (ι → ℂ))
    (hd : finrank ℂ W = Fintype.card α) :
    ∃ P : Matrix ι ι ℂ, P.det ≠ 0 ∧
      ∀ x : ι → ℂ, x ∈ W ↔ ∀ j, (x ᵥ* P) (D.coord (.inr j)) = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) W (α → ℂ) (by rw [finrank_pi, hd])
  let q := LinearEquiv.ofFinrankEq (R := ℂ) ((ι → ℂ) ⧸ W) (β → ℂ) (by
    have h := W.finrank_quotient_add_finrank
    rw [hd, finrank_pi, ← Fintype.card_congr D.coord, Fintype.card_sum] at h
    rw [finrank_pi]
    omega)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend e.toLinearMap
  let Q := q.toLinearMap.comp W.mkQ
  let f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun k =>
    Sum.elim (fun i => (LinearMap.proj i).comp L)
      (fun j => (LinearMap.proj j).comp Q) (D.coord.symm k)
  have left (x : ι → ℂ) (i) : f x (D.coord (.inl i)) = L x i := by simp [f]
  have right (x : ι → ℂ) (j) : f x (D.coord (.inr j)) = Q x j := by simp [f]
  have hW (x : ι → ℂ) : x ∈ W ↔ ∀ j, f x (D.coord (.inr j)) = 0 := by
    rw [← Submodule.Quotient.mk_eq_zero W, ← q.map_eq_zero_iff]
    simp only [right]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hw := (hW x).mpr fun j => by rw [hx]; rfl
    have hl : L x = 0 := funext fun i => by rw [← left, hx]; rfl
    have he : e ⟨x, hw⟩ = 0 := by
      change e.toLinearMap ⟨x, hw⟩ = 0
      rw [← hL]
      exact hl
    exact congrArg Subtype.val (e.map_eq_zero_iff.mp he)
  refine ⟨(LinearMap.toMatrix' f)ᵀ, ?_, fun x => ?_⟩
  · rw [det_transpose, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    simpa only [Function.Injective, LinearMap.toMatrix'_mulVec] using hf
  · rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]
    exact hW x

/-- Suppose the row operations `A` place the rows assigned to the first summand in `W`. Then one
invertible change `P` of ambient coordinates makes their second coordinate block zero on all three
sides. -/
theorem exists_zero_upperRight (F A : Frames ι) (W : Submodule ℂ (ι → ℂ))
    (hd : finrank ℂ W = Fintype.card α)
    (hw : ∀ s i, (A s * F s) (D.rows s (.inl i)) ∈ W) :
    ∃ P : Matrix ι ι ℂ, P.det ≠ 0 ∧
      ∀ s i j, (A s * F s * P) (D.rows s (.inl i)) (D.coord (.inr j)) = 0 := by
  obtain ⟨P, hp, he⟩ := D.exists_ambient_matrix W hd
  exact ⟨P, hp, fun s i j => (he _).mp (hw s i) j⟩

/-- Suppose compatible invertible row operations `A` place the rows assigned to the first summand
in `W`, and `dim W` is the number of these rows. If both child systems are square, there are bases
`L` and `H` of the two summands whose direct sum is transverse to the same column bases as `F`. -/
theorem exists_join_of_subspace [DecidableEq α] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    (u : FlagOrder U) (v : FlagOrder V) (F : FlagBases ι)
    (W : Submodule ℂ (ι → ℂ)) (hd : finrank ℂ W = Fintype.card α)
    (A : Frames ι) (ha : Bases A) (hc : CompatibleRows T A)
    (hw : ∀ s i, (A s * F.val s) (D.rows s (.inl i)) ∈ W) :
    ∃ L : FlagBases α, ∃ H : FlagBases β, ∀ G : FlagBases κ,
      Transverse T (D.join L.val H.val) G.val ↔ Transverse T F.val G.val := by
  obtain ⟨P, hp, hz⟩ := D.exists_zero_upperRight F.val A W hd hw
  exact D.exists_join_of_adapted u v F A P ha hc hp hz

end FlagSplit

/-- The span of the first `k` rows of a frame in the order given by `e`.
Here `e i` is the zero-based position of row `i` in the flag. -/
def flagPrefix (F : Matrix ι ι ℂ) (e : ι ≃ Fin n) (k : ℕ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ (F '' {j | (e j).val < k})

/-- The row `i` is a jump of `W`: adjoining it to the rows before it in the order `e` increases
the dimension of the intersection of their span with `W`. -/
def FlagJump (W : Submodule ℂ (ι → ℂ)) (F : Matrix ι ι ℂ) (e : ι ≃ Fin n) (i : ι) : Prop :=
  finrank ℂ (W ⊓ flagPrefix F e (e i).val : Submodule ℂ (ι → ℂ)) <
    finrank ℂ (W ⊓ flagPrefix F e ((e i).val + 1) : Submodule ℂ (ι → ℂ))

omit [DecidableEq ι] in
/-- At a jump, the sum of row `i` and some combination of earlier rows lies in `W`. Some vector of
the larger intersection has a nonzero coefficient on row `i`, and we divide by that
coefficient. -/
theorem FlagJump.exists_correction {W : Submodule ℂ (ι → ℂ)} {F : Matrix ι ι ℂ}
    {e : ι ≃ Fin n} {i : ι} (h : FlagJump W F e i) :
    ∃ z ∈ flagPrefix F e (e i).val, F i + z ∈ W := by
  have he : flagPrefix F e ((e i).val + 1) =
      Submodule.span ℂ {F i} ⊔ flagPrefix F e (e i).val := by
    have hs : {j | (e j).val < (e i).val + 1} =
        insert i {j | (e j).val < (e i).val} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, ← e.injective.eq_iff, ← Fin.val_inj]
      omega
    rw [flagPrefix, hs, Set.image_insert_eq (f := fun j => F j),
      Submodule.span_insert, flagPrefix]
  have hex : ∃ x ∈ W ⊓ flagPrefix F e ((e i).val + 1), x ∉ W ⊓ flagPrefix F e (e i).val := by
    by_contra! hle
    exact (not_le_of_gt h) (Submodule.finrank_mono (fun {x} hx => hle x hx))
  obtain ⟨x, hx, hn⟩ := hex
  rw [he, Submodule.mem_inf, Submodule.mem_sup] at hx
  obtain ⟨hw, y, hy, z, hz, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have ha : a ≠ 0 := by
    intro ha
    exact hn ⟨hw, by simpa [ha] using hz⟩
  refine ⟨a⁻¹ • z, Submodule.smul_mem _ _ hz, ?_⟩
  simpa only [smul_add, inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hw

omit [DecidableEq ι] in
/-- A vector spanned by the rows indexed by `S` has a coefficient vector
supported in `S`, extended by zero at all other rows. -/
private theorem exists_vecMul_supported {F : Matrix ι ι ℂ} {S : Set ι} {z : ι → ℂ}
    (hz : z ∈ Submodule.span ℂ (F '' S)) :
    ∃ c : ι → ℂ, (∀ k, c k ≠ 0 → k ∈ S) ∧ c ᵥ* F = z := by
  classical
  let t := Finset.univ.filter (fun k => k ∈ S)
  have ht : (t : Set ι) = S := by ext; simp [t]
  rw [← ht] at hz
  replace hz := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ
    (v := fun i => F i) (s := t)).mp hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨fun k => if k ∈ S then c k else 0, fun k h => by
    by_contra hk
    exact h (by simp [hk]), ?_⟩
  rw [vecMul_eq_sum, ← hc]
  unfold t
  rw [Finset.sum_filter]
  simp [ite_smul]

/-- Adding earlier rows to each row has determinant one. Reordering both
axes by `e` exhibits the operation as a unit lower triangular matrix. -/
private theorem det_add_earlier (e : ι ≃ Fin n) (C : Matrix ι ι ℂ)
    (h : ∀ i k, C i k ≠ 0 → e k < e i) : (1 + C).det = 1 := by
  have hz (i k : Fin n) (hik : i ≤ k) : C (e.symm i) (e.symm k) = 0 := by
    by_contra hn
    exact hik.not_gt (by simpa using h _ _ hn)
  rw [← det_submatrix_equiv_self e.symm, Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_eq_one (fun i _ => by simp [hz i i le_rfl])
  · intro i k hik
    change i < k at hik
    simp [hik.ne, hz i k hik.le]

/-- The rows allowed in a correction of row `i`: they must be earlier in the
given order and must satisfy every test of row `i`. -/
def correctionRows (T : Pattern ι κ) (e : Side → ι ≃ Fin n) (s : Side) (i : ι) : Set ι :=
  {k | e s k < e s i ∧ ∀ j, T s i j → T s k j}

namespace FlagSplit

variable (D : FlagSplit T U V)

/-- Suppose each row `i` assigned to the first summand can be moved into `W` by adding a
combination of the rows in `correctionRows`. Then there are three compatible invertible row
operations which place all these rows in `W` and leave the other rows unchanged. Each operation
has determinant one because its off-diagonal terms come only from strictly earlier rows. -/
theorem exists_compatible_rows_of_corrections (F : Frames ι) (W : Submodule ℂ (ι → ℂ))
    (e : Side → ι ≃ Fin n)
    (h : ∀ s i, ∃ z ∈ Submodule.span ℂ (F s '' correctionRows T e s (D.rows s (.inl i))),
      F s (D.rows s (.inl i)) + z ∈ W) :
    ∃ A : Frames ι, Bases A ∧ CompatibleRows T A ∧
      ∀ s i, (A s * F s) (D.rows s (.inl i)) ∈ W := by
  have hcoef (s : Side) (i : α) : ∃ c : ι → ℂ,
      (∀ k, c k ≠ 0 → k ∈ correctionRows T e s (D.rows s (.inl i))) ∧
      F s (D.rows s (.inl i)) + c ᵥ* F s ∈ W := by
    obtain ⟨z, hz, hw⟩ := h s i
    obtain ⟨c, hc, rfl⟩ := exists_vecMul_supported hz
    exact ⟨c, hc, hw⟩
  choose c hc hw using hcoef
  let C : Frames ι := fun s => Matrix.of fun i =>
    Sum.elim (c s) (fun _ => 0) ((D.rows s).symm i)
  have hC (s : Side) (i k : ι) (h : C s i k ≠ 0) : k ∈ correctionRows T e s i := by
    obtain ⟨a | b, rfl⟩ := (D.rows s).surjective i
    · apply hc s a k
      simpa [C] using h
    · simp [C] at h
  refine ⟨fun s => 1 + C s, ?_, ?_, ?_⟩
  · intro s
    rw [det_add_earlier (e s) _ (fun i k h => (hC s i k h).1)]
    exact one_ne_zero
  · intro s i k hne
    by_cases hik : i = k
    · subst k
      exact fun _ hj => hj
    · exact (hC s i k (by simpa [hik] using hne)).2
  · intro s i
    rw [Matrix.add_mul, Matrix.one_mul]
    change F s (D.rows s (.inl i)) + C s (D.rows s (.inl i)) ᵥ* F s ∈ W
    have hrow : C s (D.rows s (.inl i)) = c s i := by funext k; simp [C]
    rw [hrow]
    exact hw s i

/-- Suppose every row has all the tests of each later row in the order `e`. If `W` has jumps at
the rows assigned to the first summand, there are compatible invertible row operations placing
them in `W`. -/
theorem exists_compatible_rows_of_jumps (F : Frames ι) (W : Submodule ℂ (ι → ℂ))
    (e : Side → ι ≃ Fin n)
    (he : ∀ s i k, e s k < e s i → ∀ j, T s i j → T s k j)
    (hj : ∀ s i, FlagJump W (F s) (e s) (D.rows s (.inl i))) :
    ∃ A : Frames ι, Bases A ∧ CompatibleRows T A ∧
      ∀ s i, (A s * F s) (D.rows s (.inl i)) ∈ W := by
  apply D.exists_compatible_rows_of_corrections F W e
  intro s i
  obtain ⟨z, hz, hw⟩ := (hj s i).exists_correction
  refine ⟨z, ?_, hw⟩
  have hs : {k | (e s k).val < (e s (D.rows s (.inl i))).val} ⊆
      correctionRows T e s (D.rows s (.inl i)) :=
    fun k hk => ⟨hk, he s _ k hk⟩
  exact Submodule.span_mono (Set.image_mono (f := fun k => F s k) hs) hz

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]

/-- Suppose each row assigned to the first summand can be moved into `W` by adding a combination
of earlier rows which satisfy all its tests. For square child systems there are bases `L` and `H`
of the two summands whose direct sum is transverse to the same column bases as `F`. The other
earlier rows need not satisfy the tests. -/
theorem exists_join_of_corrections (u : FlagOrder U) (v : FlagOrder V) (F : FlagBases ι)
    (W : Submodule ℂ (ι → ℂ)) (hd : finrank ℂ W = Fintype.card α)
    (e : Side → ι ≃ Fin n)
    (h : ∀ s i, ∃ z ∈ Submodule.span ℂ (F.val s '' correctionRows T e s (D.rows s (.inl i))),
      F.val s (D.rows s (.inl i)) + z ∈ W) :
    ∃ L : FlagBases α, ∃ H : FlagBases β, ∀ G : FlagBases κ,
      Transverse T (D.join L.val H.val) G.val ↔ Transverse T F.val G.val := by
  obtain ⟨A, ha, hc, hw⟩ := D.exists_compatible_rows_of_corrections F.val W e h
  exact D.exists_join_of_subspace u v F W hd A ha hc hw

/-- Suppose every row has all the tests of each later row in the orders `e`, and `W` has jumps at
the rows assigned to the first summand. For square child systems there are bases `L` and `H` of
the two summands whose direct sum is transverse to the same column bases as `F`. -/
theorem exists_join_of_jumps (u : FlagOrder U) (v : FlagOrder V) (F : FlagBases ι)
    (W : Submodule ℂ (ι → ℂ)) (hd : finrank ℂ W = Fintype.card α)
    (e : Side → ι ≃ Fin n)
    (he : ∀ s i k, e s k < e s i → ∀ j, T s i j → T s k j)
    (hj : ∀ s i, FlagJump W (F.val s) (e s) (D.rows s (.inl i))) :
    ∃ L : FlagBases α, ∃ H : FlagBases β, ∀ G : FlagBases κ,
      Transverse T (D.join L.val H.val) G.val ↔ Transverse T F.val G.val := by
  obtain ⟨A, ha, hc, hw⟩ := D.exists_compatible_rows_of_jumps F.val W e he hj
  exact D.exists_join_of_subspace u v F W hd A ha hc hw

end FlagSplit

/-- Positions of the row vectors in the flag order of the box tests.
The two inputs use the given order. The complementary output uses its reverse. -/
def boxRowOrder (t : ι ≃ Fin n) : Side → ι ≃ Fin n
  | .left => t
  | .right => t
  | .out => t.trans Fin.revPerm

omit [Fintype ι] [DecidableEq ι] in
/-- The row order has the same positions as the Schubert convention of
`SmoothHornSections`. -/
theorem boxRowOrder_apply (t : ι ≃ Fin n) (s : Side) (i : ι) :
    boxRowOrder t s i = flagIndex s (t i) := by
  cases s <;> rfl

omit [Fintype ι] [DecidableEq ι] in
/-- For box patterns every earlier vector has all the tests of a later one.
On the output this uses the contrapositive of diagram membership. -/
theorem boxes_earlier {w : ℕ} (t : ι ≃ Fin n) (q : κ ≃ Fin w) (μ ν lam : YoungDiagram)
    (s : Side) (i k : ι) (h : boxRowOrder t s k < boxRowOrder t s i) :
    ∀ j, boxes t q μ ν lam s i j → boxes t q μ ν lam s k j := by
  rw [boxRowOrder_apply, boxRowOrder_apply] at h
  intro j hj
  cases s with
  | left => exact μ.up_left_mem h.le le_rfl hj
  | right => exact ν.up_left_mem h.le le_rfl hj
  | out => exact fun hm => hj (lam.up_left_mem (Fin.rev_lt_rev.mp h).le le_rfl hm)

/-- For the three box patterns, suppose `W` has jumps at the rows assigned to the first summand
and `dim W` is the number of these rows. For square child systems there are bases `L` and `H` of
the two summands whose direct sum is transverse to the same column bases as `F`. The compatibility
of the row operations follows from `boxes_earlier`. This is the replacement of `F` in the proof
that (8) is injective. -/
theorem FlagSplit.exists_join_of_box_jumps [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {w : ℕ} {t : ι ≃ Fin n} {q : κ ≃ Fin w} {μ ν lam : YoungDiagram}
    (D : FlagSplit (boxes t q μ ν lam) U V)
    (u : FlagOrder U) (v : FlagOrder V) (F : FlagBases ι)
    (W : Submodule ℂ (ι → ℂ)) (hd : finrank ℂ W = Fintype.card α)
    (hj : ∀ s i, FlagJump W (F.val s) (boxRowOrder t s) (D.rows s (.inl i))) :
    ∃ L : FlagBases α, ∃ H : FlagBases β, ∀ G : FlagBases κ,
      Transverse (boxes t q μ ν lam) (D.join L.val H.val) G.val ↔
        Transverse (boxes t q μ ν lam) F.val G.val :=
  D.exists_join_of_jumps u v F W hd (boxRowOrder t) (boxes_earlier t q μ ν lam) hj

end UnionCorr.KTT
