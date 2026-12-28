import StanleyConj.GenKTTCommonFlags

/-!
# Counting selected flag equations

We prove inequality (7) of `notes/geometric_ktt/horn_separation.md`, §4, and its application in §5
to both signs of a column perturbation.

A `FlagSelection` consists of `k` rows on each side and a `k`-dimensional subspace `W`, such that
each selected row vector lies in `W` modulo the earlier vectors of its flag. Suppose the box
equations of a triple are square and have only the zero solution. A linear map which vanishes on
`W` and satisfies the equations on the unselected rows also satisfies those on the selected rows,
by induction in the flag order, so it is zero. Hence the number of equations on the selected rows
is at most `k * w`, the dimension of the space of linear maps from `W` to the `w`-dimensional
target. This argument uses the given bases and does not choose adapted ones.
-/

noncomputable section
namespace UnionCorr.KTT
open StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags
open Matrix Finset Perturb
variable {n w k : ℕ} {U V : Triple} {F : Frames (Fin n)} {G : Frames (Fin w)}

variable {S : Fin 3 → Finset ℕ} {W : Submodule ℂ (Fin n → ℂ)}

/-- The index of a side in a triple of row sets: 0 and 1 for the two inputs and 2 for the
output. -/
def flagSide : Side → Fin 3
  | .left => 0
  | .right => 1
  | .out => 2

/-- The span of the vectors strictly earlier than row `i` in the flag on side `s`. The input flags
read the diagram rows in increasing order of their labels, and the output flag in decreasing
order. -/
def earlierRows (F : Frames (Fin n)) (s : Side) (i : Fin n) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((F s) '' {a | flagIndex s a < flagIndex s i})

/-- Selections `S` of `k` rows on each side, adapted to a common `k`-dimensional subspace `W`. The
rows are labelled as in the diagrams, and the labels of padded zero rows are allowed. -/
structure FlagSelection (F : Frames (Fin n)) (S : Fin 3 → Finset ℕ)
    (W : Submodule ℂ (Fin n → ℂ)) (k : ℕ) : Prop where
  /-- Every selected index belongs to the ambient row range. -/
  bounded : ∀ t, S t ⊆ range n
  /-- Each flag contributes the same number of rows. -/
  card : ∀ t, (S t).card = k
  /-- The common subspace has dimension equal to that number. -/
  rank : Module.finrank ℂ W = k
  /-- Each selected row vector is the sum of a vector of `W` and a combination of earlier vectors
  of its flag. -/
  rows : ∀ s (i : Fin n), i.val ∈ S (flagSide s) → F s i ∈ W ⊔ earlierRows F s i

/-- Selections of `k` rows are adapted to a `k`-dimensional `W` if every selected row vector lies
in `W`. -/
theorem FlagSelection.of_mem (hb : ∀ t, S t ⊆ range n) (hc : ∀ t, (S t).card = k)
    (hw : Module.finrank ℂ W = k)
    (hm : ∀ s (i : Fin n), i.val ∈ S (flagSide s) → F s i ∈ W) :
    FlagSelection F S W k :=
  ⟨hb, hc, hw, fun s i hi => Submodule.mem_sup_left (hm s i hi)⟩

/-- Selections of `k` rows are adapted to a `k`-dimensional `W` if every selected row vector lies
in `W` after adding some combination of strictly earlier vectors of its flag. The combination may
depend on the row. -/
theorem FlagSelection.of_add_mem (hb : ∀ t, S t ⊆ range n) (hc : ∀ t, (S t).card = k)
    (hw : Module.finrank ℂ W = k)
    (hm : ∀ s (i : Fin n), i.val ∈ S (flagSide s) →
      ∃ v ∈ earlierRows F s i, F s i + v ∈ W) :
    FlagSelection F S W k := by
  refine ⟨hb, hc, hw, fun s i hi => ?_⟩
  obtain ⟨v, hv, h⟩ := hm s i hi
  exact Submodule.mem_sup.mpr
    ⟨_, h, -v, (earlierRows F s i).neg_mem hv, add_neg_cancel_right _ _⟩

/-- The natural box pattern in the given rectangle, with the complementary
output rows. -/
private abbrev pattern (V : Triple) (n w : ℕ) : Pattern (Fin n) (Fin w) :=
  boxes (Equiv.refl (Fin n)) (Equiv.refl (Fin w)) V.1 V.2.1 V.2.2

/-- Earlier vectors in a flag have every column test imposed on a later
vector. On the output side this uses the complement of the diagram. -/
private theorem earlier_box {s : Side} {a i : Fin n} {j : Fin w}
    (ha : flagIndex s a < flagIndex s i) (hi : pattern V n w s i j) :
    pattern V n w s a j := by
  cases s <;> simp only [pattern, boxes, Equiv.refl_apply, YoungDiagram.mem_iff_lt_rowLen,
    flagIndex, Fin.rev_lt_rev] at ha hi ⊢
  · exact hi.trans_le (V.1.rowLen_anti _ _ ha.le)
  · exact hi.trans_le (V.2.1.rowLen_anti _ _ ha.le)
  · exact fun h => hi (h.trans_le (V.2.2.rowLen_anti _ _ ha.le))

/-- A matrix vanishing on the plane and satisfying all unselected equations
also satisfies each selected equation, by induction in the flag order. -/
private theorem recover_rows (hs : FlagSelection F S W k) (M : Matrix (Fin n) (Fin w) ℂ)
    (hw : ∀ x ∈ W, x ᵥ* M = 0)
    (hu : ∀ s (i : Fin n) j, pattern V n w s i j → i.val ∉ S (flagSide s) →
      entries F G M s i j = 0)
    (s : Side) (i : Fin n) (j : Fin w) (hi : pattern V n w s i j) :
    entries F G M s i j = 0 := by
  induction i using (measure fun a : Fin n => (flagIndex s a).val).wf.induction with
  | h i ih =>
    by_cases hsel : i.val ∈ S (flagSide s)
    · let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
        (LinearMap.proj j).comp ((M * (G s)ᵀ).vecMulLinear)
      have he (a : Fin n) : L (F s a) = entries F G M s a j := by
        unfold entries
        rw [Matrix.mul_assoc]
        rfl
      have hle : W ⊔ earlierRows F s i ≤ LinearMap.ker L := by
        refine sup_le ?_ (Submodule.span_le.mpr ?_)
        · intro x hx
          change (x ᵥ* (M * (G s)ᵀ)) j = 0
          rw [← vecMul_vecMul, hw x hx, zero_vecMul]
          rfl
        · rintro _ ⟨a, ha, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, he]
          exact ih a ha (earlier_box ha hi)
      rw [← he]
      exact hle (hs.rows s i hsel)
    · exact hu s i j hi hsel

/-- An equation belongs to the selection if its row is selected on its side. -/
private abbrev selected (S : Fin 3 → Finset ℕ) {T : Pattern (Fin n) (Fin w)}
    (p : equations T) : Prop :=
  p.val.2.1.val ∈ S (flagSide p.val.1)

/-- Restriction to the plane, together with the equations on the remaining
rows, determines the unknown matrix. Since the complete system is square,
at most `k * w` equations can be on the selected rows. -/
private theorem selected_le (ht : FlagTest V F G) (hs : FlagSelection F S W k) :
    Fintype.card {p : equations (pattern V n w) // selected S p} ≤ k * w := by
  let T := pattern V n w
  let R : Matrix (Fin n) (Fin w) ℂ →ₗ[ℂ] (W →ₗ[ℂ] Fin w → ℂ) :=
    { toFun := fun M => M.vecMulLinear.domRestrict W
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro x
        exact vecMul_add A B x.val
      map_smul' := by
        intro c A
        apply LinearMap.ext
        intro x
        exact vecMul_smul x.val c A }
  let L : Matrix (Fin n) (Fin w) ℂ →ₗ[ℂ] ({p : equations T // ¬selected S p} → ℂ) :=
    { toFun := fun M p => entries F G M p.val.val.1 p.val.val.2.1 p.val.val.2.2
      map_add' := by
        intro A B
        funext p
        simp only [entries, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
      map_smul' := by
        intro c A
        funext p
        simp only [entries, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
          RingHom.id_apply] }
  have hinj : Function.Injective (R.prod L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have hr : R M = 0 := congrArg Prod.fst hM
    have hl : L M = 0 := congrArg Prod.snd hM
    apply ht.transverse
    apply recover_rows hs
    · exact fun x hx => LinearMap.congr_fun hr ⟨x, hx⟩
    · exact fun s i j hj hi => congrFun hl ⟨⟨(s, i, j), hj⟩, hi⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  have he : Fintype.card (equations T) = n * w := by
    rw [← Fintype.card_congr ht.ordering, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hc := Fintype.card_subtype_le (selected S (T := T))
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Module.finrank_prod,
    Module.finrank_linearMap, hs.rank, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_subtype_compl, he, Fintype.card_fin, Fintype.card_fin] at hd
  change Fintype.card {p : equations T // selected S p} ≤ k * w
  omega

open scoped Classical in
/-- Count selected equations by side, then by row, keeping the original
row indices on all three sides. -/
private theorem count_by_row (T : Pattern (Fin n) (Fin w)) (S : Fin 3 → Finset ℕ) :
    Fintype.card {p : equations T // selected S p} =
      ∑ s, ∑ i : Fin n, if i.val ∈ S (flagSide s) then Fintype.card {j // T s i j} else 0 := by
  let e : {p : equations T // selected S p} ≃
      {p : Side × Fin n × Fin w // T p.1 p.2.1 p.2.2 ∧ p.2.1.val ∈ S (flagSide p.1)} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Side × Fin n × Fin w => T p.1 p.2.1 p.2.2)
      (fun p => p.2.1.val ∈ S (flagSide p.1))
  rw [Fintype.card_congr e, Fintype.card_subtype, ← Nat.cast_id (Finset.card _),
    ← Finset.sum_boole, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ S (flagSide s)
  · simp only [hi, and_true, ite_true, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  · simp [hi]

open scoped Classical in
/-- Sum the lengths of the selected rows of one flag, given its number
of equations in each row. Boundedness permits summing over natural indices. -/
private theorem count_side (T : Pattern (Fin n) (Fin w)) (s : Side)
    (I : Finset ℕ) (hI : I ⊆ range n) (f : ℕ → ℕ)
    (hf : ∀ i, Fintype.card {j // T s i j} = f i.val) :
    (∑ i : Fin n, if i.val ∈ I then Fintype.card {j // T s i j} else 0) = ∑ i ∈ I, f i := by
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ I then f i else 0),
    Finset.sum_ite_mem, inter_eq_right.mpr hI]

/-- **Inequality (7), §4.** Suppose the row frames `F` pass the flag test of `V` in width `w`, and
the selections `S` are adapted to a `k`-dimensional subspace. Add the lengths of the selected
input rows and the complementary lengths `w - V.2.2.rowLen i` of the selected output rows. The sum
is at most `k * w`. -/
theorem FlagTest.count_le (ht : FlagTest V F G) (hs : FlagSelection F S W k) :
    (∑ i ∈ S 0, V.1.rowLen i) + (∑ i ∈ S 1, V.2.1.rowLen i) +
      (∑ i ∈ S 2, (w - V.2.2.rowLen i)) ≤ k * w := by
  classical
  let T := pattern V n w
  have h := selected_le ht hs
  rw [count_by_row, sum_sides] at h
  have h₀ (i : Fin n) : Fintype.card {j // T .left i j} = V.1.rowLen i.val := by
    simp only [T, pattern, boxes, Equiv.refl_apply, YoungDiagram.mem_iff_lt_rowLen]
    exact Fintype.card_fin_lt_of_le ((V.1.rowLen_anti 0 i.val (Nat.zero_le _)).trans ht.left.2)
  have h₁ (i : Fin n) : Fintype.card {j // T .right i j} = V.2.1.rowLen i.val := by
    simp only [T, pattern, boxes, Equiv.refl_apply, YoungDiagram.mem_iff_lt_rowLen]
    exact Fintype.card_fin_lt_of_le ((V.2.1.rowLen_anti 0 i.val (Nat.zero_le _)).trans ht.right.2)
  have h₂ (i : Fin n) : Fintype.card {j // T .out i j} = w - V.2.2.rowLen i.val := by
    simp only [T, pattern, boxes, Equiv.refl_apply, YoungDiagram.mem_iff_lt_rowLen]
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_fin_lt_of_le ((V.2.2.rowLen_anti 0 i.val (Nat.zero_le _)).trans ht.out.2)]
  rw [← count_side T .left (S 0) (hs.bounded 0) V.1.rowLen h₀,
    ← count_side T .right (S 1) (hs.bounded 1) V.2.1.rowLen h₁,
    ← count_side T .out (S 2) (hs.bounded 2) (fun i => w - V.2.2.rowLen i) h₂]
  exact h

/-- Inequality (7) after cancelling the term `k * w` of the output rows. The total length of the
selected input rows is at most the total length of the selected output rows. -/
theorem FlagTest.gap_le (ht : FlagTest V F G) (hs : FlagSelection F S W k) :
    gap V S ≤ 0 := by
  have h := ht.count_le hs
  rw [Finset.sum_tsub_distrib (S 2) (fun i _ =>
    (V.2.2.rowLen_anti 0 i (Nat.zero_le _)).trans ht.out.2),
    Finset.sum_const, smul_eq_mul, hs.card] at h
  change total V.1 (S 0) + total V.2.1 (S 1) - total V.2.2 (S 2) ≤ 0
  simp only [total, ← Nat.cast_sum]
  omega

/-- The inequality of `FlagTest.gap_le` for row frames which pass the flag test of `V` for some
width and some column bases. -/
theorem HasFlagTest.gap_le (ht : HasFlagTest V F) (hs : FlagSelection F S W k) :
    gap V S ≤ 0 := by
  obtain ⟨_, _, h⟩ := ht
  exact h.gap_le hs

variable {F₀ : Frames (Fin U.2.2.length)} {W₀ : Submodule ℂ (Fin U.2.2.length → ℂ)}

/-- The inequality of `FlagTest.gap_le` for the piece `U` itself, when the row frames pass the
tests of `U` and of its perturbations. -/
theorem PotentialFlag.gap_le (hf : PotentialFlag U F₀) (hs : FlagSelection F₀ S W₀ k) :
    gap U S ≤ 0 :=
  hf.original.gap_le hs

/-- **Equality in (7), §5.** Suppose the row frames `F₀` pass the tests of `U` and of both signs
of every column perturbation. If selections of `k` rows adapted to one plane give equality in (7)
for `U`, then in every column of each diagram the selected rows are the fraction
`k / U.2.2.length` of all rows reaching it. Here `U.2.2.length` is the number of output rows. The
proof applies (7) to both signs. The selected rows form the second factor of the
`ProportionalRowSplit`. -/
theorem PotentialFlag.proportionalRowSplit (hf : PotentialFlag U F₀)
    (hs : FlagSelection F₀ S W₀ k) (he : gap U S = 0) :
    ProportionalRowSplit U (fac2 U.1 U.2.1 U.2.2 (S 0) (S 1) (S 2))
      (fac1 U.1 U.2.1 U.2.2 (S 0) (S 1) (S 2)) k U.2.2.length := by
  rw [← hs.card 2]
  apply ColumnPerturbation.proportionalRowSplit_of_tests S (hs.bounded 2) he
  intro t c hc
  obtain ⟨P, M, hp, hm, hP, hM⟩ := hf.tests ⟨t, ⟨c, hc⟩⟩
  exact ⟨_, P, M, hp, hm, hP.gap_le hs, hM.gap_le hs⟩

end UnionCorr.KTT
