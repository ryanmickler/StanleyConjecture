import StanleyConj.ShiftedTableau
import StanleyConj.Schur
import StanleyConj.ShiftedMolevRule

/-!
# Multiplicity one in the double Schur rule

The integer parameters z specialize to −k for shifted Schur functions.
Changing one successive difference to zero identifies the same output
corner when the two input diagrams are exchanged.
-/

open YoungDiagram Finset
open scoped Classical

noncomputable section
namespace ShiftedJack.Molev

variable {μ ν lam : YoungDiagram} {T : Filling}

/-- The box added by a bar is the next box in the indicated row. -/
def added (T : Filling) (b : ℕ × ℕ) : ℕ × ℕ :=
  (T.e b.1 b.2,T.r b.2 (T.e b.1 b.2))

/-- Each barred cell adds a distinct box, and every box of the skew
shape is added. This checks the defect in the endpoint convention. -/
theorem balance (h : Valid μ ν lam T) :
    μ.size + ν.size = lam.size + (loose μ T).card := by
  let s := μ.cells.filter fun b => ¬ Free T b.1 b.2
  have step {a j : ℕ} (ha : (a,j) ∈ s) :
      T.r (j+1) (T.e a j) = T.r j (T.e a j) + 1 :=
    ((h.step _ _).resolve_left (mem_filter.mp ha).2).1
  have inc {a i j k : ℕ} (ha : (a,j) ∈ s) (hk : j < k) (he : T.e a j = T.e i k) :
      T.r j (T.e a j) < T.r k (T.e i k) := by
    rw [← he]
    exact (step ha).symm.le.trans (h.mono _ hk)
  have H : s.card = (lam.cells \ ν.cells).card := by
    apply card_bij (fun b _ => added T b)
    · rintro ⟨a,j⟩ ha
      have hn := (h.start (T.e a j)).symm.le.trans (h.mono _ (Nat.zero_le j))
      have hl := h.le (j+1) (T.e a j)
      rw [step ha] at hl
      exact mem_sdiff.mpr ⟨mem_iff_lt_rowLen.mpr hl,
        fun he => (not_lt.mpr hn) (mem_iff_lt_rowLen.mp he)⟩
    · rintro ⟨a,j⟩ ha ⟨i,k⟩ hi he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      change T.e a j = T.e i k at he₁
      change T.r j (T.e a j) = T.r k (T.e i k) at he₂
      rcases lt_trichotomy j k with hj | rfl | hj
      · exact ((inc ha hj he₁).ne he₂).elim
      · rcases lt_trichotomy a i with hw | rfl | hw
        · exact ((h.cols _ _ _ hw (mem_filter.mp hi).1).ne he₁.symm).elim
        · rfl
        · exact ((h.cols _ _ _ hw (mem_filter.mp ha).1).ne he₁).elim
      · exact ((inc hi hj he₁.symm).ne he₂.symm).elim
    · rintro ⟨t,r⟩ ht
      obtain ⟨hl,hn⟩ := mem_sdiff.mp ht
      have hn' : T.r 0 t ≤ r := by
        rw [h.start]
        exact le_of_not_gt fun e => hn (mem_iff_lt_rowLen.mpr e)
      have aux (k : ℕ) (hk : r < T.r k t) : ∃ x ∈ s, added T x = (t,r) := by
        induction k with
        | zero => omega
        | succ j ih =>
          by_cases e : r < T.r j t
          · exact ih e
          rcases h.step j t with f | ⟨f,a,ha,he⟩
          · omega
          refine ⟨(a,j),mem_filter.mpr ⟨ha,?_⟩,?_⟩
          · change ¬ Free T a j
            unfold Free; rw [he]; omega
          · change (T.e a j,T.r j (T.e a j)) = _
            rw [he, show T.r j t = r by omega]
      obtain ⟨x,hx,he⟩ := aux (μ.rowLen 0) (by rw [h.finish _ _ le_rfl]; exact mem_iff_lt_rowLen.mp hl)
      exact ⟨x,hx,he⟩
  have H' := card_filter_add_card_filter_not (s := μ.cells) (fun b => Free T b.1 b.2)
  have hsub : ν.cells ⊆ lam.cells := fun _ hb => h.sub hb
  have := card_le_card hsub
  rw [card_sdiff_of_subset hsub] at H
  change (loose μ T).card + s.card = μ.size at H'
  unfold YoungDiagram.size at *
  omega

/-- First parameter index, the one-based label minus the length of its row. -/
def left (T : Filling) (b : ℕ × ℕ) : ℤ :=
  (T.e b.1 b.2 : ℤ) + 1 - T.r b.2 (T.e b.1 b.2)

/-- Second parameter index, the one-based label minus the content. -/
def right (T : Filling) (b : ℕ × ℕ) : ℤ :=
  (T.e b.1 b.2 : ℤ) + 1 - b.2 + b.1

/-- The product for a single bounded tableau in Molev (2.2). -/
def wt (μ : YoungDiagram) (T : Filling) (z : ℤ → ℤ) :=
  ∏ b ∈ loose μ T, (z (left T b) - z (right T b))

/-- Sum of the double Schur weights over a finite tableau index set. -/
def total (μ : YoungDiagram) (S : Finset Filling) (z : ℤ → ℤ) :=
  ∑ T ∈ S, wt μ T z

/-- The data of a bounded tableau fit in a finite type. Record each
entry by its output box and each intermediate partition by a subset
of the output. After the last column the chain is constant. -/
theorem finite_valid (μ ν lam : YoungDiagram) : {T | Valid μ ν lam T}.Finite := by
  let F := {T : Filling // Valid μ ν lam T}
  let code : F → (μ.cells → lam.cells) × (Fin (μ.rowLen 0) → Finset lam.cells) :=
    fun T => (fun c => ⟨(T.val.e c.val.1 c.val.2,c.val.2),
      mem_iff_lt_rowLen.mpr (T.property.bound_cell c.property)⟩,
      fun k => univ.filter fun c => c.val.2 < T.val.r k.val c.val.1)
  have step (T U : F) (e : code T = code U) (k t : ℕ) : T.val.r k t ≤ U.val.r k t := by
    by_cases hk : μ.rowLen 0 ≤ k
    · rw [T.property.finish _ _ hk,U.property.finish _ _ hk]
    by_contra! h
    let c := (t,U.val.r k t)
    have hc : c ∈ lam.cells := mem_iff_lt_rowLen.mpr (h.trans_le (T.property.le k t))
    have he := congrFun (congrArg Prod.snd e) ⟨k,lt_of_not_ge hk⟩
    have hm : (⟨c,hc⟩ : lam.cells) ∈ (code T).2 ⟨k,lt_of_not_ge hk⟩ := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [he] at hm
    exact lt_irrefl _ (mem_filter.mp hm).2
  have inj : Function.Injective code := by
    intro T U e
    have he : T.val.e = U.val.e := by
      funext a j
      by_cases h : (a,j) ∈ μ
      · exact congrArg (fun b : lam.cells => b.val.1)
          (congrFun (congrArg Prod.fst e) ⟨(a,j),h⟩)
      · rw [T.property.empty _ _ h,U.property.empty _ _ h]
    have hr : T.val.r = U.val.r :=
      funext fun k => funext fun t => le_antisymm (step T U e k t) (step U T e.symm k t)
    apply Subtype.ext
    exact congrArg₂ Filling.mk he hr
  exact Set.finite_coe_iff.mp (Finite.of_injective code inj)

/-- All bounded barred tableaux for the two inputs and the output. -/
def tabs (μ ν lam : YoungDiagram) := (finite_valid μ ν lam).toFinset

/-- Membership in the tableau index set is validity of the column data. -/
theorem mem_tabs : T ∈ tabs μ ν lam ↔ Valid μ ν lam T :=
  Set.Finite.mem_toFinset _

/-- Evaluation of the double Schur coefficient at an integer sequence. -/
def doubleLR (μ ν lam : YoungDiagram) (z : ℤ → ℤ) :=
  total μ (tabs μ ν lam) z

/-- Shifted Schur multiplication in Molev's Corollary 3.3 normalization. -/
def shiftedLR (μ ν lam : YoungDiagram) := doubleLR μ ν lam (fun k => -k)

/-- **Molev's double Littlewood–Richardson rule**, restricted to input symmetry and its ordinary
degree. The sum in (2.2) is symmetric in the two shapes for arbitrary integer parameters. In defect
zero it is the ordinary Schur coefficient.

**Source.** A. I. Molev, [*Littlewood–Richardson polynomials*](https://doi.org/10.1016/j.jalgebra.2008.02.034),
J. Algebra 321 (2009), [arXiv:0704.0065v3](https://arxiv.org/pdf/0704.0065v3#page=7),
Theorem 2.1, (2.2) and the paragraph following it, p. 7, and Corollary 2.9, p. 13. The
specialization to shifted Schur coefficients is Corollary 3.3, (3.4), pp. 16–17.

**Proof.** The Lean proof is in `ShiftedMolevProof.lean` and `ShiftedMolevRule.lean` and has no
admitted result. As in §2 of the paper, the coefficients of a product of double Schur polynomials
are determined by a recurrence. The paper compares them with the tableau sum by a bijection on
barred tableaux. We use operators on diagrams and a determinant for this step.

**Comparison with the source.** The v3 PDF was checked on 12 December 2026 for the column reading
order, boundedness, summation, symmetry and the specialization in (3.4), and on 28 December 2026 for
the results used in the proof. The two labels of each difference have been restored to one-based
indexing. Each column of the reverse tableau has distinct labels. The barred labels are therefore
recorded exactly by the changes in row lengths, and their increasing reading order makes the
endpoint partition condition sufficient. The sum is empty when containment fails. Its finiteness is
proved above. -/
theorem molev_0704_0065v3_thm_2_1_double_lr (μ ν lam : YoungDiagram) :
    (∀ z, doubleLR μ ν lam z = doubleLR ν μ lam z) ∧
      (μ.size + ν.size = lam.size →
        (shiftedLR μ ν lam : ℚ) = _root_.lrCoeff μ ν lam) := by
  constructor
  · intro z
    let n := max (max μ.length ν.length) lam.length
    have hμ : μ.length ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hν : ν.length ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hlam : lam.length ≤ n := le_max_right _ _
    have h1 := Proof.unboundedLR_eq_sum_valid z hlam (tabs μ ν lam) (fun _ => mem_tabs)
    have h2 := Proof.unboundedLR_eq_sum_valid z hlam (tabs ν μ lam) (fun _ => mem_tabs)
    rw [show doubleLR μ ν lam z = Proof.unboundedLR z z n μ ν lam from h1.symm,
      show doubleLR ν μ lam z = Proof.unboundedLR z z n ν μ lam from h2.symm]
    exact Proof.unboundedLR_symm_int hμ hν hlam z
  · intro hd
    let n := max (max (max μ.length ν.length) lam.length) (μ.size + ν.size)
    have hμ : μ.length ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hν : ν.length ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hlam : lam.length ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn_deg : μ.size + ν.size ≤ n := le_max_right _ _
    have hshift : (shiftedLR μ ν lam : ℚ) =
        Proof.unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν lam := by
      rw [Proof.unboundedLR_eq_sum_valid (fun _ => (0 : ℚ)) hlam (tabs μ ν lam) (fun _ => mem_tabs)]
      unfold shiftedLR doubleLR total wt
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hloose : loose μ T = ∅ := by
        have hb := balance (mem_tabs.mp hT)
        exact Finset.card_eq_zero.mp (by omega)
      simp [hloose]
    rw [hshift]
    exact Proof.unboundedLR_zero_eq_lrCoeff hμ hν hlam hn_deg hd
      (fun ρ => ⟨tabs μ ν ρ, fun _ => mem_tabs⟩) (fun _ _ h => balance h)

/-- The double coefficient is symmetric in the two inputs. -/
theorem swap (μ ν lam : YoungDiagram) (z : ℤ → ℤ) :
    doubleLR μ ν lam z = doubleLR ν μ lam z :=
  (molev_0704_0065v3_thm_2_1_double_lr μ ν lam).1 z

/-- In defect zero the shifted Schur coefficient is the ordinary one. -/
theorem top_eq (hd : μ.size + ν.size = lam.size) :
    (shiftedLR μ ν lam : ℚ) = _root_.lrCoeff μ ν lam :=
  (molev_0704_0065v3_thm_2_1_double_lr μ ν lam).2 hd

/-- All specialized differences in (2.2) are at least one. -/
theorem one_le_factor (h : Valid μ ν lam T) {b : ℕ × ℕ} (hb : b ∈ loose μ T) :
    1 ≤ -left T b - -right T b := by
  rcases b with ⟨a,j⟩
  obtain ⟨ha,hf⟩ := mem_filter.mp hb
  have H := h.reach (h.bound_cell (show (a,j) ∈ μ from ha))
  change Free T a j at hf
  unfold Free at hf
  simp only [left,right]
  omega

/-- Every valid tableau contributes at least one. -/
theorem one_le_wt (h : Valid μ ν lam T) : 1 ≤ wt μ T (fun k => -k) :=
  Finset.one_le_prod fun _ hb => one_le_factor h hb

/-- Multiplicity one forces a unique bounded tableau with unit factors. -/
theorem single (hc : shiftedLR μ ν lam = 1) :
    ∃ T, Valid μ ν lam T ∧ Unique μ ν lam T ∧ Units μ T := by
  have hle : ((tabs μ ν lam).card : ℤ) ≤ shiftedLR μ ν lam := by
    simpa [shiftedLR, doubleLR, total] using (Finset.sum_le_sum (s := tabs μ ν lam)
      (f := fun _ => (1 : ℤ)) (g := fun U => wt μ U (fun k => -k))
      (fun U hU => one_le_wt (mem_tabs.mp hU)))
  have hne : (tabs μ ν lam).Nonempty := by
    by_contra! hn
    simp [shiftedLR, doubleLR, total, hn] at hc
  obtain ⟨U,he⟩ := card_eq_one.mp (show (tabs μ ν lam).card = 1 from by
    have := card_pos.mpr hne; omega)
  have hv := mem_tabs.mp (show U ∈ tabs μ ν lam by simp [he])
  refine ⟨U,hv,fun W hw => ?_,?_⟩
  · exact (mem_singleton.mp (he ▸ (mem_tabs.mpr hw) : W ∈ ({U} : Finset Filling))).symm
  simp only [shiftedLR,doubleLR,total,he,sum_singleton,wt] at hc
  intro a j ha hf
  have hb : (a,j) ∈ loose μ U := mem_filter.mpr ⟨ha,hf⟩
  let f := fun b => -left U b - -right U b
  have h1 : 1 ≤ ∏ b ∈ (loose μ U).erase (a,j), f b :=
    Finset.one_le_prod fun _ hm => one_le_factor hv (mem_of_mem_erase hm)
  have h2 : 1 ≤ f (a,j) := one_le_factor hv hb
  have hx := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans h2)
  rw [one_mul, prod_erase_mul _ _ hb, show (∏ b ∈ loose μ U, f b) = 1 from hc] at hx
  simp only [f,left,right] at hx h2
  omega

/-- The isolated parameter difference of a removable box. -/
def root (z : ℤ → ℤ) (b : ℕ × ℕ) :=
  z ((b.1 : ℤ) - b.2) - z ((b.1 : ℤ) - b.2 + 1)

/-- With a unique unit tableau all parameters occur in simple differences. -/
theorem simple (h : Valid μ ν lam T) (un : Unique μ ν lam T) (u : Units μ T) (z : ℤ → ℤ) :
    doubleLR μ ν lam z =
      ∏ b ∈ loose μ T, root z (T.e 0 b.2,b.2) := by
  have he : tabs μ ν lam = {T} := by
    ext U
    rw [mem_tabs, mem_singleton]
    exact ⟨fun hu => (un U hu).symm, fun e => e.symm ▸ h⟩
  rw [doubleLR,total,he,sum_singleton,wt]
  apply Finset.prod_congr rfl
  rintro ⟨a,j⟩ hb
  obtain ⟨ha,hf⟩ := mem_filter.mp hb
  obtain ⟨rfl,he'⟩ := h.top u (show (a,j) ∈ μ from ha) hf
  simp only [left,right,root,he']
  congr 2 <;> omega

/-- Distinct removable boxes have distinct row minus column indices. -/
theorem corner_ext {s i : ℕ} {t j : ℕ} (h : Corner lam (s,i)) (g : Corner lam (t,j))
    (he : (s : ℤ) - i = (t : ℤ) - j) : (s,i) = (t,j) := by
  have h1 : lam.rowLen s = i+1 := h.1
  have h2 : lam.rowLen t = j+1 := g.1
  rcases le_total s t with e|e
  · have := lam.rowLen_anti _ _ e; exact Prod.ext (by omega) (by omega)
  · have := lam.rowLen_anti _ _ e; exact Prod.ext (by omega) (by omega)

/-- Setting one successive difference to zero detects its corner after
interchanging the inputs. -/
theorem common (hc : shiftedLR μ ν lam = 1) (h : Valid μ ν lam T)
    (un : Unique μ ν lam T) (u : Units μ T) {b : ℕ × ℕ} (hb : b ∈ loose μ T) :
    Shared μ ν lam (T.e 0 b.2,b.2) := by
  rcases b with ⟨a,j⟩
  obtain ⟨ha,hf⟩ := mem_filter.mp hb
  obtain ⟨rfl,_⟩ := h.top u (show (a,j) ∈ μ from ha) hf
  have hs := corners h un u ha hf
  refine ⟨?_,hs⟩
  have hc' : shiftedLR ν μ lam = 1 := (swap ν μ lam _).trans hc
  obtain ⟨U,hU,hun,hu⟩ := single hc'
  let r := (T.e 0 j : ℤ) - j
  let z := fun m : ℤ => -m + if r < m then 1 else 0
  have hz (s k : ℕ) : root z (s,k) = 0 ↔ (s : ℤ) - k = r := by
    simp only [root,z]
    split_ifs <;> omega
  have he := swap μ ν lam z
  rw [simple h un u, simple hU hun hu,
    Finset.prod_eq_zero (f := fun b => root z (T.e 0 b.2,b.2)) hb ((hz _ _).mpr rfl), eq_comm, Finset.prod_eq_zero_iff] at he
  obtain ⟨⟨i,k⟩,hk,hz'⟩ := he
  obtain ⟨hi,hf'⟩ := mem_filter.mp hk
  obtain ⟨rfl,_⟩ := hU.top hu (show (i,k) ∈ ν from hi) hf'
  obtain ⟨hx,hy⟩ := corners hU hun hu hi hf'
  rw [← corner_ext hy hs.2 ((hz _ _).mp hz')]
  exact hx

/-- A strictly shifted Schur coefficient of one forces defect one, a
unique common corner, and a single simple difference before specialization. -/
theorem strict (hc : shiftedLR μ ν lam = 1) (hd : lam.size < μ.size + ν.size) :
    μ.size + ν.size = lam.size + 1 ∧
    ∃ b, Shared μ ν lam b ∧ (∀ c, Shared μ ν lam c → b = c) ∧
      ∀ z, doubleLR μ ν lam z = root z b := by
  obtain ⟨T,h,un,u⟩ := single hc
  have hs := balance h
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (loose μ T).card by omega)
  have hh := common hc h un u hb
  have he : loose μ T = {b} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hb, fun c hmem => ?_⟩
    have H := shared_unique h u (common hc h un u hmem) hh
    exact Prod.ext (((h.top u (mem_filter.mp hmem).1 (mem_filter.mp hmem).2).1).trans
      (h.top u (mem_filter.mp hb).1 (mem_filter.mp hb).2).1.symm) (Prod.mk.inj H).2
  rw [he, card_singleton] at hs
  refine ⟨hs,_,hh,fun _ hx => shared_unique h u hh hx,fun z => ?_⟩
  rw [simple h un u, he, prod_singleton]

/-- The size defect of every multiplicity-one triple is zero or one. -/
theorem defect (hc : shiftedLR μ ν lam = 1) :
    μ.size + ν.size = lam.size ∨ μ.size + ν.size = lam.size + 1 := by
  obtain ⟨T,h,_⟩ := single hc
  have := balance h
  by_cases hd : lam.size < μ.size + ν.size
  · exact Or.inr (strict hc hd).1
  · exact Or.inl (by omega)

end ShiftedJack.Molev
