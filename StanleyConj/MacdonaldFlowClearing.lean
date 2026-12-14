import StanleyConj.MacdonaldFlowPairing

/-!
# The clearing factors and the empty word

The direct edges in `fd31fdf:notes/bdd_kernel_flows.md`, §1,
*Clearing and the pairing*, multiply the kernel by the finite product Δ.
Here we give a bijection for the empty word in the full universal graph
for arbitrary n, R, s. A binary choice at every lattice box and level
gives one forward flow. All the intermediate positions are unused.
-/

noncomputable section

open Finset YoungDiagram SymFun EnumerativeCombinatorics UnionCorr.Windowing

namespace MacdonaldFlow

variable {n R s : ℕ}

/-- Direct-edge labels in source, sink, level order. -/
abbrev Label (n s : ℕ) := Fin n × Fin n × Fin s

/-- Embed an arbitrary subset of the clearing edges in the forward graph. -/
def directFlow (D : Label n s → Bool) : Flow n R s
  | .inr (.inr (.inr e)) => if D e then 1 else 0
  | _ => 0

/-- The return flow sends each direct edge back to its source. -/
def directTable (D : Label n s → Bool) (r : Return n) : ℤ :=
  ∑ a : Fin s, if D (r.2, r.1, a) then 1 else 0

/-- Every binary choice satisfies the return capacity and admits an
integer completion, independently of the number of intermediate vertices. -/
theorem directFlow_mem (D : Label n s → Bool) : directFlow D ∈ flows n R s := by
  rw [mem_flows, mem_latticePoints_iff]
  refine ⟨directTable D, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, graph, intVec, Sum.elim_inl,
      Sum.elim_inr, directFlow, Int.cast_zero, zero_mul, sum_const_zero, zero_add]
    rw [sum_comm (s := (univ : Finset (Fin n))), ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    simp only [directTable, Int.cast_sum, ← sum_mul]
    ring
  · rintro ((a | b | c | d) | r)
    · simp [intVec, directFlow]
    · simp [intVec, directFlow]
    · simp [intVec, directFlow]
    · simp [intVec, directFlow]
      split <;> norm_num
    · simp only [intVec, Sum.elim_inr, directTable, Int.cast_sum]
      exact sum_nonneg fun _ _ => by split <;> norm_num
  · intro j i a
    simp [intVec, direct, directFlow]
    split <;> norm_num
  · intro r
    simp only [intVec, Sum.elim_inr, directTable, Int.cast_sum]
    calc
      _ ≤ ∑ _ : Fin s, (1 : ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp

/-- A purely direct flow has zero intermediate throughput. -/
theorem directFlow_zero (D : Label n s → Bool) (a : Fin R) :
    throughput (directFlow D) a = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h := (mem_filter.mp he).2
  rcases e with b | c | d | e
  · rfl
  · rfl
  · rfl
  · cases h

/-- Read the direct edge subset of a forward flow. -/
def directBits (f : Flow n R s) (e : Label n s) := decide (f (direct e.1 e.2.1 e.2.2) = 1)

/-- Conservation and nonnegativity force all other coordinates of a flow
with no intermediate throughput to vanish. -/
theorem directFlow_bits {f : Flow n R s} (hf : f ∈ flows n R s)
    (hz : ∀ a, throughput f a = 0) : directFlow (directBits f) = f := by
  have h := (mem_flows_iff_cuts f).mp hf |>.1
  have hx (a : Fin R) : outflow (intVec f) (.inr (.inl a)) = 0 := by
    simpa only [throughput, outflow, intVec, Int.cast_sum, Int.cast_zero] using
      congrArg (Int.cast : ℤ → ℝ) (hz a)
  have he (e : Forward n R s) (a : Fin R)
      (ha : (graph n R s).src (.inl e) = .inr (.inl a) ∨
        (graph n R s).dst (.inl e) = .inr (.inl a)) : f e = 0 := by
    have hv : intVec f e = 0 := by
      rcases ha with hs | hd
      · exact (sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i)).mp (hx a) e
          (mem_filter.mpr ⟨mem_univ _, hs⟩)
      · exact (sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i)).mp
          ((h.2.2 a).symm.trans (hx a)) e (mem_filter.mpr ⟨mem_univ _, hd⟩)
    exact Int.cast_eq_zero.mp hv
  funext e
  rcases e with ⟨j, a⟩ | ⟨a, i⟩ | ⟨p, b⟩ | ⟨j, i, a⟩
  · exact (he _ a (.inr rfl)).symm
  · exact (he _ a (.inl rfl)).symm
  · exact (he _ p.val.1 (.inl rfl)).symm
  · have hl : 0 ≤ f (direct j i a) := by
      have hb := h.1 (direct j i a)
      unfold intVec at hb
      exact_mod_cast hb
    have hu : f (direct j i a) ≤ 1 := by
      have hb := h.2.1 j i a
      unfold intVec at hb
      exact_mod_cast hb
    change (if decide (f (direct j i a) = 1) then (1 : ℤ) else 0) = f (direct j i a)
    simp only [decide_eq_true_eq]
    split <;> omega

/-- The contribution of one clearing label, including both endpoint variables. -/
def directTerm (X Z : Fin n → QQt) (e : Label n s) (used : Bool) : QQt :=
  if used then -(u ^ e.2.2.val) * (Z e.2.1 * X e.1) else 1

/-- The monomial of a direct flow is the product of its occupied lattice
boxes, with multiplicity across distinct clearing levels. -/
theorem direct_kernel (X Z : Fin n → QQt) (D : Label n s → Bool) :
    kernel X Z (margins (directFlow D : Flow n R s)) =
      ∏ e, if D e then Z e.2.1 * X e.1 else 1 := by
  have hr (i : Fin n) : (margins (directFlow D : Flow n R s)).1 i =
      ∑ j : Fin n, ∑ a : Fin s, if D (j, i, a) then (1 : ℤ) else 0 := by
    simp only [margins]
    rw [sum_filter]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, graph, directFlow]
    simp
  have hc (j : Fin n) : (margins (directFlow D : Flow n R s)).2 j =
      ∑ i : Fin n, ∑ a : Fin s, if D (j, i, a) then (1 : ℤ) else 0 := by
    simp only [margins]
    rw [sum_filter]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, graph, directFlow]
    simp
  have hp (y : QQt) (b : Fin n → Fin s → Bool) :
      y ^ (∑ i, ∑ a, if b i a then (1 : ℤ) else 0).toNat =
        ∏ i, ∏ a, if b i a then y else 1 := by
    have ht : ∑ i, ∑ a, (if b i a then (1 : ℤ) else 0) =
        ((∑ i, ∑ a, if b i a then (1 : ℕ) else 0 : ℕ) : ℤ) := by simp
    rw [ht, Int.toNat_natCast]
    simp only [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => prod_congr rfl fun a _ => by split <;> simp
  unfold kernel
  simp only [hr, hc, hp, Fintype.prod_prod_type]
  rw [prod_comm (s := (univ : Finset (Fin n))), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by split <;> simp_all only [one_mul]

/-- There are no block factors for the empty word. All direct signs
multiply independently, one for each occupied label. -/
theorem direct_weight (X Z : Fin n → QQt) (D : Label n s → Bool) :
    wordWeight ⊥ (directFlow D : Flow n R s) *
      kernel X Z (margins (directFlow D : Flow n R s)) =
      ∏ e, directTerm X Z e (D e) := by
  have hz : (⊥ : YoungDiagram).length = 0 :=
    Nat.eq_zero_of_le_zero ((length_le_size _).trans MacCongruence.size_bot'.le)
  rw [direct_kernel, wordWeight, ite_eq_left (fun a _ => directFlow_zero D a), hz,
    range_zero, prod_empty, mul_one]
  simp only [Fintype.prod_sum_type, directFlow, edgeWeight, ite_true, prod_const_one, one_mul]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rcases e with ⟨j, i, a⟩
  by_cases h : D (j, i, a) = true <;> simp [directTerm, h]

/-- For every number of intermediate positions the empty word gives the
same clearing product. The sum ranges over the projected lattice points. -/
theorem empty_word_kernel (X Z : Fin n → QQt) (R s : ℕ) :
    latticeSum (fun f : Flow n R s => wordWeight ⊥ f * kernel X Z (margins f)) =
      ∏ i, ∏ j, ∏ p ∈ range s, (1 - u ^ p * (Z i * X j)) := by
  classical
  let S := (flows n R s).filter fun f => ∀ a : Fin R, throughput f a = 0
  let v (f : Flow n R s) := wordWeight ⊥ f * kernel X Z (margins f)
  calc
    _ = ∑ f ∈ S, v f := by
      symm
      refine sum_subset (filter_subset _ _) fun f hf hn => ?_
      have hz : ¬ ∀ a : Fin R, (⊥ : YoungDiagram).size ≤ a.val → throughput f a = 0 :=
        fun h => hn (mem_filter.mpr ⟨hf, fun a => h a (by rw [MacCongruence.size_bot']; omega)⟩)
      unfold v
      rw [wordWeight, ite_eq_right hz, zero_mul]
    _ = ∑ D : Label n s → Bool, ∏ e, directTerm X Z e (D e) := by
      symm
      refine sum_bij' (fun D _ => directFlow D) (fun f _ => directBits f)
        (fun D _ => mem_filter.mpr ⟨directFlow_mem D, directFlow_zero D⟩)
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro D _
        funext e
        rcases e with ⟨j, i, a⟩
        by_cases h : D (j, i, a) = true <;> simp [directBits, directFlow, direct, h]
      · intro f hf
        exact directFlow_bits (mem_filter.mp hf).1 (mem_filter.mp hf).2
      · intro D _
        exact (direct_weight (R := R) X Z D).symm
    _ = _ := by
      rw [← Fintype.prod_sum (directTerm X Z)]
      simp only [Fintype.prod_prod_type, Fintype.sum_bool, directTerm, Bool.false_eq_true,
        ite_true, ite_false]
      rw [prod_comm]
      refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
      rw [← Fin.prod_univ_eq_prod_range (fun p => 1 - u ^ p * (Z i * X j)) s]
      exact prod_congr rfl fun a _ => by ring

/-- Base case of the cleared operator identity for arbitrary endpoints
and arbitrary R and s. -/
theorem clearedWordIdentity_empty (ν lam : YoungDiagram) (R s : ℕ) :
    ClearedWordIdentity ν lam R s ⊥ := by
  have hw : (⊥ : YoungDiagram).rowLens = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_rowLens]
    exact Nat.eq_zero_of_le_zero ((length_le_size _).trans MacCongruence.size_bot'.le)
  rw [ClearedWordIdentity, wordSum, empty_word_kernel, hw, pathSum]
  simp [clearedProduct, clearedBox, Nat.Ico_zero_eq_range]

section Width

variable {ν lam σ ρ κ : YoungDiagram}

/-- A horizontal step in the interval from ν to λ has size at most the
number of growing columns. Projecting its new cells onto columns is injective. -/
theorem horizontal_step_le {d : ℕ} (hν : ν ≤ σ) (hρ : ρ ∈ hStrips σ d)
    (hl : ρ ≤ lam) : d ≤ growingColumns ν lam := by
  classical
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf] at hρ
  have hcard : (skew σ ρ).card = d := by
    rw [skew, card_sdiff_of_subset hρ.2.1]
    change ρ.size - σ.size = d
    omega
  have hinj : Set.InjOn Prod.snd (↑(skew σ ρ) : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ hi ⟨l, m⟩ hl' he
    change j = m at he
    subst m
    have ha := mem_skew_col.mp hi
    have hb := mem_skew_col.mp hl'
    have hc := MacDual.colLen_le_succ_of_hstrip hρ.2.2 j
    have : i = l := by omega
    rw [this]
  have hsub : colsOf (skew σ ρ) ⊆ colsOf (skew ν lam) := by
    intro j hj
    have hj' := mem_colsOf_skew.mp hj
    exact mem_colsOf_skew.mpr
      ((colLen_mono hν j).trans_lt (hj'.trans_le (colLen_mono hl j)))
  rw [← hcard, ← card_image_of_injOn hinj]
  exact card_le_card hsub

/-- A nonzero horizontal fibre stays in the interval from ν to λ and
uses at most n columns in every block. -/
private theorem fibre_width (f : Flow (growingColumns ν lam) R s)
    (w : List ℕ) (σ : YoungDiagram) (D : Record (growingColumns ν lam) s)
    (hν : ν ≤ σ) (h : horizontalFibre ν lam f w σ D ≠ 0) :
    σ ≤ lam ∧ ∀ d ∈ w, d ≤ growingColumns ν lam := by
  classical
  induction w generalizing σ D with
  | nil =>
    have he : σ = lam := by
      by_contra hn
      exact h (by simp [horizontalFibre, hn])
    exact ⟨he.le, by simp⟩
  | cons d w ih =>
    rw [horizontalFibre] at h
    obtain ⟨ρ, hρ, hn⟩ := exists_ne_zero_of_sum_ne_zero h
    have hσ : σ ≤ ρ := (mem_filter.mp hρ).2.1
    obtain ⟨hl, hw⟩ := ih ρ _ (hν.trans hσ) (right_ne_zero_of_mul hn)
    refine ⟨hσ.trans hl, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact horizontal_step_le hν hρ hl
    · exact hw _ hb

/-- Oversized blocks give zero in the Pieri sum. -/
theorem pieriSum_width (k R s : ℕ) (hw : ¬ ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) :
    pieriSum ν lam k R s κ = 0 := by
  classical
  unfold pieriSum latticeSum pieriWeight
  refine sum_eq_zero fun f _ => mul_eq_zero_of_right _ (sum_eq_zero fun σ hσ => ?_)
  have hν : ν ≤ σ := (mem_filter.mp hσ).2.1
  by_contra hn
  exact hw (fibre_width _ _ _ _ hν (right_ne_zero_of_mul hn)).2

/-- Oversized blocks also give zero in the edge sum because their block
coefficient vanishes independently of the edge flows. -/
theorem wordSum_width (R s : ℕ) (hw : ¬ ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) :
    wordSum ν lam R s κ = 0 := by
  push Not at hw
  obtain ⟨d, hd, hg⟩ := hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  have hi' : i ∈ range κ.length := mem_range.mpr (List.mem_range.mp hi)
  unfold wordSum latticeSum
  refine sum_eq_zero fun f _ => mul_eq_zero_of_left ?_ _
  unfold wordWeight
  split
  · apply mul_eq_zero_of_right
    refine prod_eq_zero hi' ?_
    exact ite_eq_right (not_le.mpr hg)
  · rfl

/-- Difference operators of degree greater than the alphabet size have
no subsets of the required cardinality. -/
theorem pathSum_width (X : Fin n → QQt) (F : (Fin n → ℕ) → QQt)
    (w : List ℕ) (a : Fin n → ℕ) (hw : ¬ ∀ d ∈ w, d ≤ n) :
    pathSum X F w a = 0 := by
  induction w generalizing a with
  | nil => simp at hw
  | cons d w ih =>
    rw [pathSum]
    refine sum_eq_zero fun I hI => ?_
    have hd : d ≤ n := by
      rw [← (mem_powersetCard.mp hI).2]
      simpa using card_le_univ I
    have ht : ¬ ∀ b ∈ w, b ≤ n := by
      intro h
      exact hw (by simpa using And.intro hd h)
    rw [ih _ ht, mul_zero]

/-- Both checks are automatic whenever any block exceeds the alphabet. -/
theorem comparisons_width (k R s : ℕ) (hw : ¬ ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) :
    ClearedWordIdentity ν lam R s κ ∧ StripShiftIdentity ν lam k R s κ := by
  unfold ClearedWordIdentity StripShiftIdentity
  rw [pieriSum_width k R s hw, wordSum_width R s hw,
    pathSum_width _ _ _ _ hw, pathSum_width _ _ _ _ hw, mul_zero]
  exact ⟨rfl, rfl⟩

end Width

/-- Finite word comparisons restricted to blocks that fit the alphabet.
`fittingWordComparisons_iff` reduces this to clearing nonempty words. -/
def FittingWordComparisons (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  0 < μ.length → μ.size + ν.size = lam.size → ν ≤ lam → ¬ ExcessOverlap ν lam (μ.colLen 1) →
    ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      (∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) →
      (κ ≠ ⊥ → ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ) ∧
      StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ

/-- Reduce the pairing formula to words of nonzero coefficient whose
blocks fit the source alphabet. The empty clearing product and
oversized blocks are handled directly. The strip and clearing
identities used in this reduction are proved in `MacdonaldFlowStripShift`
and `MacdonaldFlowKernelClearing` respectively. Their combination is
`MacdonaldFlow.macPair_eq_flowPairing`. -/
theorem macPair_eq_flowPairing_of_fittingWords {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram}
    (hc : FittingWordComparisons P μ ν lam) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam := by
  classical
  apply macPair_eq_flowPairing_of_wordComparisons hP
  intro hm hd hn ho κ hκ hz
  by_cases hw : ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam
  · obtain ⟨he, hp⟩ := hc hm hd hn ho κ hκ hz hw
    refine ⟨?_, hp⟩
    by_cases h : κ = ⊥
    · subst κ
      exact clearedWordIdentity_empty _ _ _ _
    exact he h
  exact comparisons_width _ _ _ hw

end MacdonaldFlow
