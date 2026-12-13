import StanleyConj.HoneycombLeaf
import StanleyConj.HoneycombFlags

/-!
# A total rank test for the split rule

The degree argument of `notes/stanley_8_5/canonical_diagram/interval_rule.md` (6d4d077, §3)
can be summed over all leg indices. The total dimension of the positive
first weights is then the output size by the weight-zero theorem. This
avoids using a separate result about the ranks of the y-weight subbundles.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open Finset
open scoped Classical
variable {n N : ℕ} {T A B : Triple}

/-- The common square bounds all widths in both orientations. -/
theorem Triple.width_le (h : T.Fits n) (s : Fin 3) (i : ℕ) : T.d s i ≤ n := by
  by_contra! hn
  have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
    (show n < (T.part s).rowLen i from hn))
  have hz : (T.part s).colLen n = 0 := by
    simpa [Triple.d] using (h s n le_rfl).2
  omega

/-- Every hook class of a fitted triple occurs inside the common square. -/
theorem box_bound (h : T.Fits n) (b : Cells T) :
    (boxAL b).1 < n ∧ (boxAL b).2 < n := by
  have hu (s : Fin 3) (c : (T.part s).cells) :
      (T.part s).arm c.val < n ∧ (T.part s).leg c.val < n := by
    have hx : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le
      (mem_iff_lt_rowLen.mp c.property) (Triple.width_le h s _))
    have ha : (T.part s).rowLen c.val.1 ≤ n := Triple.width_le h s _
    have ht : T.dual.Fits n := by
      intro r i hi
      exact ⟨(h r i hi).2, by simpa [Triple.d] using (h r i hi).1⟩
    have hb : (T.part s).colLen c.val.2 ≤ n := by
      simpa [Triple.d] using Triple.width_le ht s c.val.2
    unfold arm leg
    omega
  rcases b with x | x | x
  · exact hu 0 x
  · exact hu 1 x
  · exact hu 2 x

/-- All rows are free relations once the arm reaches the common bound. -/
theorem geometric_full (h : T.Fits n) (l a : ℕ) (ha : n ≤ a) :
    geometric n T a l = ⊤ := by
  have hx (s : Fin 3) (i : ℕ) (v : ChartVar (T.part s) → ℂ) :
      xRow (T.part s) a l i v = 0 := by
    have he : (T.part s).rowLen i ≤ a := (Triple.width_le h s i).trans ha
    simp [xRow, Nat.not_lt.mpr he]
  have hv (z : Piece T a l) (i : Row n) : observe T n a l z i = 0 := by
    simp only [observe, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hx 0 _ _
    · exact hx 1 _ _
    · exact hx 2 _ _
  apply top_unique
  intro u _
  refine mem_geometric.mpr ⟨fun i hi => (hi ?_).elim, fun z => by simp [hv]⟩
  exact (Nat.sub_le _ _).trans ((Triple.width_le h _ _).trans ha)

/-- Counting effective lower hooks across the square gives the output
size for every weight-zero diagram. The output flip enters via dictWeight. -/
theorem total_lower (h : T.Fits n) (hN : n ≤ N) (D : StanleyDiagram T.μ T.ν T.lam)
    (hw : weight D = 0) :
    (∑ l ∈ range N, ∑ a ∈ range N, armLegCount D (a,l) .L) = T.lam.size := by
  obtain ⟨U,rfl⟩ := (diagOf_bijective _ _ _).surjective D
  rw [dictWeight] at hw
  have hh (b : Cells T) : boxAL b ∈ (range N ×ˢ range N) := by
    obtain ⟨ha,hl⟩ := box_bound h b
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  rw [Finset.sum_comm, ← Finset.sum_product']
  have he : (∑ p ∈ range N ×ˢ range N, armLegCount (diagOf U) p .L) = Uᶜ.card := by
    simp only [armLegCount, Finset.card_filter]
    rw [Finset.sum_comm]
    have hu : Uᶜ = univ.filter (fun b => b ∉ U) := by ext; simp
    rw [hu, Finset.card_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ U <;> simp [boxState_diagOf, hb, hh b]
  exact he.trans (by omega)

/-- The total dimension of the tangent pieces with positive first
coordinate is the output size. This uses only the weight condition. -/
theorem total_piece (hc : T.One) (fit : T.Fits n) (hN : n ≤ N) :
    (∑ l ∈ range N, ∑ a ∈ range N, finrank ℂ (Piece T a l)) = T.lam.size := by
  obtain ⟨⟨D,hD⟩,hall⟩ := canonical_arm_leg_counts hc
  have h := total_lower fit hN D ((hall D).mp hD).1
  simpa only [hD, lower_count_eq_finrank hc] using h

/-- The kept row coordinates form a basis for E. -/
theorem eligible_rank (T : Triple) (n a l : ℕ) :
    finrank ℂ (eligible ℂ n T a l) = ∑ r : Row n, if Kept T a l r then 1 else 0 := by
  let e : eligible ℂ n T a l ≃ₗ[ℂ] ({r : Row n // Kept T a l r} → ℂ) :=
    { toFun := fun u r => u.val r
      invFun := fun v => ⟨fun r => if h : Kept T a l r then v ⟨r,h⟩ else 0,
        fun r hr => dif_neg hr⟩
      left_inv := fun u => by
        ext r
        by_cases hr : Kept T a l r
        · simp [hr]
        · simp [hr, u.property r hr]
      right_inv := fun v => by ext r; simp [r.property]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype, Finset.card_filter]

/-- The dimension contributed by one row, summed over all arm indices
below N, is N minus its width drop. -/
theorem row_degree (T : Triple) (N l : ℕ) (r : Row n) :
    (∑ a ∈ range N, if Kept T a l r then 1 else 0) =
      N - (T.d r.1 r.2 - T.d r.1 (r.2.val+l)) := by
  let d := T.d r.1 r.2 - T.d r.1 (r.2.val+l)
  have he : (range N).filter (fun a => Kept T a l r) = Ico d N := by
    ext i
    simp [Kept, d, and_comm]
  rw [← Finset.sum_filter, he, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

/-- The total dimension of a row filtration over the first N arm indices. -/
def degree (N : ℕ) (F : ℕ → Submodule ℂ (Rows ℂ n)) : ℕ :=
  ∑ a ∈ range N, finrank ℂ (F a)

/-- Width drops are additive at a split, so the degree of E is additive
after subtracting the ambient dimension at each index. -/
theorem eligible_split (cut : Split T A B) (fit : T.Fits n) (hN : n ≤ N) (l : ℕ) :
    degree N (fun a => eligible ℂ n T a l) + N * finrank ℂ (Rows ℂ n) =
      degree N (fun a => eligible ℂ n A a l) + degree N (fun a => eligible ℂ n B a l) := by
  have he (U : Triple) : degree N (fun a => eligible ℂ n U a l) =
      ∑ r : Row n, (N - (U.d r.1 r.2 - U.d r.1 (r.2.val+l))) := by
    simp only [degree, eligible_rank]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    exact row_degree U N l r
  have hm : N * finrank ℂ (Rows ℂ n) = ∑ _ : Row n, N := by
    simp [Rows, mul_comm]
  rw [he, he, he, hm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hw := Triple.width_le fit r.1 r.2
  have ha := A.anti r.1 (show r.2.val ≤ r.2.val+l by omega)
  have hb := B.anti r.1 (show r.2.val ≤ r.2.val+l by omega)
  rw [cut.widths] at hw
  rw [cut.widths, cut.widths]
  omega

/-- The geometric relations form a subspace of the kept rows. -/
theorem geometric_le (n : ℕ) (T : Triple) (a l : ℕ) :
    geometric n T a l ≤ eligible ℂ n T a l := fun _ hu => (mem_geometric.mp hu).1

/-- At a fixed leg the degree difference is the sum of tangent dimensions. -/
theorem geometric_degree (fit : T.Fits n) (N l : ℕ) :
    degree N (fun a => geometric n T a l) + (∑ a ∈ range N, finrank ℂ (Piece T a l)) =
      degree N (fun a => eligible ℂ n T a l) := by
  rw [degree, degree, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hr := geometric_rank fit a l
  have he := Submodule.finrank_mono (geometric_le n T a l)
  omega

/-- The arm-by-arm sum of the intersections of geometric relations
of two boundaries at leg l. -/
def joint (n : ℕ) (A B : Triple) (l a : ℕ) :=
  convolution ℂ (fun b => geometric n A b l) (fun b => geometric n B b l) a

/-- The degree bound for the two child filtrations. -/
theorem joint_degree (fa : A.Fits n) (fb : B.Fits n) (hN : 2*n ≤ N)
    {l : ℕ} (ha : Monotone fun a => geometric n A a l)
    (hb : Monotone fun a => geometric n B a l) :
    degree N (joint n A B l) + N * finrank ℂ (Rows ℂ n) ≤
      degree N (fun a => geometric n A a l) + degree N (fun a => geometric n B a l) := by
  have hd := diagonal_end (F := fun a => geometric n A a l) (G := fun a => geometric n B a l)
    (geometric_full fa l) (geometric_full fb l) hN
  exact (Nat.add_le_add_right (diagonal_sum ha hb N) _).trans hd.le

/-- The one-sided tangent input at a split. The annihilators increase
with the arm. At each pair of nonnegative indices, every common row
functional of the two children occurs at the sum index on the parent.
The index zero includes all functionals. This is the inclusion from
separated supports in §3 of the honeycomb hooks note. -/
def CollisionAt (n : ℕ) (T A B : Triple) : Prop :=
  ∀ l, Monotone (fun a => geometric n A a l) ∧ Monotone (fun a => geometric n B a l) ∧
    ∀ a i j, i + j = a+1 →
      flag (fun b => geometric n A b l) i ⊓ flag (fun b => geometric n B b l) j ≤
        (geometric n T a l).dualAnnihilator

/-- At a horizontal split the sizes add on each side. -/
theorem Split.side_size (cut : Split T A B) (fit : T.Fits n) (s : Fin 3) :
    (T.part s).size = (A.part s).size + (B.part s).size := by
  have he (i : ℕ) : (T.part s).rowLen i = (A.part s).rowLen i + (B.part s).rowLen i := cut.widths s i
  have hg (ρ : YoungDiagram) (h : ∀ i, n ≤ i → ρ.rowLen i = 0) :
      ρ.size = ∑ i ∈ range n, ρ.rowLen i := by
    have hi (c : ℕ × ℕ) (hc : c ∈ ρ.cells) : c.1 ∈ range n := by
      apply mem_range.mpr
      by_contra! hn
      have hlt := mem_iff_lt_rowLen.mp hc
      rw [h _ hn] at hlt
      omega
    simp only [rowLen_eq_card, YoungDiagram.row, card_filter]
    rw [sum_comm, show ρ.size = ∑ _ ∈ ρ.cells, 1 by simp [YoungDiagram.size]]
    exact sum_congr rfl fun c hc => by simp [hi c hc]
  have ht (i : ℕ) (hi : n ≤ i) : (T.part s).rowLen i = 0 := (fit s i hi).1
  have hz (i : ℕ) (hi : n ≤ i) : (A.part s).rowLen i + (B.part s).rowLen i = 0 :=
    (he i).symm.trans (ht i hi)
  rw [hg _ ht, hg (A.part s) (fun i hi => (Nat.add_eq_zero_iff.mp (hz i hi)).1),
    hg (B.part s) (fun i hi => (Nat.add_eq_zero_iff.mp (hz i hi)).2), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => he i

/-- At a horizontal split the output sizes add. -/
theorem Split.size (cut : Split T A B) (fit : T.Fits n) :
    T.lam.size = A.lam.size + B.lam.size := cut.side_size fit 2

/-- A one-sided collision inclusion already forces equality at every
arm and leg. The sum of tangent dimensions is the output size, so the
degree inequalities at each leg must all be equalities. -/
theorem geometric_split (cut : Split T A B) (ht : T.One) (ha : A.One) (hb : B.One)
    (ft : T.Fits n) (fa : A.Fits n) (fb : B.Fits n) (hc : CollisionAt n T A B)
    (a l : ℕ) : geometric n T a l = joint n A B l a := by
  let N := 2*n + a + l + 1
  have hN : 2*n ≤ N := by unfold N; omega
  have hn : n ≤ N := by omega
  have hle (i j : ℕ) : geometric n T i j ≤ joint n A B j i :=
    convolution_of_flag_test (hc j).1 (hc j).2.1 ((hc j).2.2 i)
  let w (U : Triple) (j : ℕ) := ∑ i ∈ range N, finrank ℂ (Piece U i j)
  have hd (j : ℕ) : degree N (fun i => geometric n T i j) ≤ degree N (joint n A B j) :=
    sum_le_sum fun i _ => Submodule.finrank_mono (hle i j)
  have hj (j : ℕ) :
      degree N (joint n A B j) + (w A j + w B j) ≤
        degree N (fun i => geometric n T i j) + w T j := by
    have h₁ := joint_degree fa fb hN (hc j).1 (hc j).2.1
    have h₂ := eligible_split cut ft hn j
    have h₃ := geometric_degree ft N j
    have h₄ := geometric_degree fa N j
    have h₅ := geometric_degree fb N j
    unfold w
    omega
  have hw : (∑ j ∈ range N, (w A j + w B j)) = ∑ j ∈ range N, w T j := by
    rw [sum_add_distrib, show ∑ j ∈ range N, w A j = _ from total_piece ha fa hn,
      show ∑ j ∈ range N, w B j = _ from total_piece hb fb hn,
      show ∑ j ∈ range N, w T j = _ from total_piece ht ft hn, cut.size ft]
  have heq := (sum_eq_sum_iff_of_le (fun j _ => (show w A j + w B j ≤ w T j by
    have := hj j; have := hd j; omega))).mp hw l (mem_range.mpr (by unfold N; omega))
  have he : degree N (fun i => geometric n T i l) = degree N (joint n A B l) := by
    have := hj l
    have := hd l
    omega
  apply Submodule.eq_of_le_of_finrank_eq (hle a l)
  exact (sum_eq_sum_iff_of_le fun i _ => Submodule.finrank_mono (hle i l)).mp he a
    (mem_range.mpr (by unfold N; omega))

end UnionCorr.StanleySmooth.Honeycomb
end
