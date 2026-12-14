import StanleyConj.MacdonaldFlowPairing

/-!
# The direct edges, the empty word and words with oversized blocks

This module proves the cleared word identity (`MacdonaldFlow.ClearedWordIdentity`)
for the empty word and both word identities for words with a block larger than
the number n of sources. It then reduces the edge and block formula for the
integral Macdonald pairing G_T = ⟨J_μ J_ν, J_λ⟩_{q,t} to the word identities for
the remaining words (`MacdonaldFlow.FittingWordComparisons`). This is a step in
the proof of `MacdonaldFlow.macPair_eq_flowPairing`.

## Notation

* A direct label (`MacdonaldFlow.Label n s`) is a triple (j, i, a) of a source j,
  a sink i and a level a < s. A set D of direct labels gives the flow
  (`MacdonaldFlow.directFlow D`) with value 1 on the direct edges in D and value 0
  on all other forward edges.
* u := t⁻¹. For source nodes X and sink nodes Z, an occupied direct edge
  (j, i, a) contributes −u^a Z_i X_j (`MacdonaldFlow.directTerm`).
* The cleared numerator of a word κ, the Pieri sum of κ and the shift sum are as
  in `MacdonaldFlowPairing`. A block of κ is a row of κ, and its size is the
  row length.

## Main results

* `MacdonaldFlow.empty_word_marginMonomial`: for all n, R and s, the sum over the integer
  points of the flow polytope of the edge and block weight of the empty word
  times the monomial Z^r X^c of the margins is the product
  ∏_{i,j} ∏_{p<s} (1 − u^p Z_i X_j). Only the flows of sets D of direct labels
  can have nonzero weight, and each set D gives one integer point.
* `MacdonaldFlow.clearedWordIdentity_empty`: the cleared word identity holds for
  the empty word, for all ν, λ, R and s.
* `MacdonaldFlow.comparisons_width`: if some row of κ is longer than n, both word
  identities hold, since the cleared numerator, the Pieri sum and the shift sum
  of κ are all zero.
* `MacdonaldFlow.macPair_eq_flowPairing_of_fittingWords`: if P is a Macdonald
  family and the word identities hold for the nonempty words with nonzero input
  weight whose rows have length at most n (with only the strip shift identity
  for the empty word; `MacdonaldFlow.FittingWordComparisons`), then G_T equals
  the flow pairing (`MacdonaldFlow.flowPairing`).

## Sources

The direct edges are the clearing edges of the note `bdd_kernel_flows.md`, §1,
"Clearing and the pairing", on the unpushed branch `codex/bdd-circular-lattice`
(commit `fd31fdf`). They implement multiplication by the product
∏_{i,j} ∏_{p<s} (1 − u^p Z_i X_j).
-/

noncomputable section

open Finset YoungDiagram SymFun EnumerativeCombinatorics UnionCorr.Windowing

namespace MacdonaldFlow

variable {n R s : ℕ}

/-- The labels (j, i, a) of the direct edges: source j, sink i and level a < s,
in that order. -/
abbrev Label (n s : ℕ) := Fin n × Fin n × Fin s

/-- The flow of a set D of direct labels: value 1 on the direct edges in D and
value 0 on every other forward edge. -/
def directFlow (D : Label n s → Bool) : Flow n R s
  | .inr (.inr (.inr e)) => if D e then 1 else 0
  | _ => 0

/-- The return table of a set D of direct labels: the entry at (sink i, source j)
is the number of levels a with (j, i, a) in D. -/
def directTable (D : Label n s → Bool) (r : Return n) : ℤ :=
  ∑ a : Fin s, if D (r.2, r.1, a) then 1 else 0

/-- For every set D of direct labels and every R, the flow of D is an integer
point of the flow polytope (`MacdonaldFlow.flows n R s`). The return table of D
(`MacdonaldFlow.directTable`) completes it to a feasible circulation. -/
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

/-- The flow of a set of direct labels has throughput zero at every intermediate
vertex. -/
theorem directFlow_zero (D : Label n s → Bool) (a : Fin R) :
    throughput (directFlow D) a = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h := (mem_filter.mp he).2
  rcases e with b | c | d | e
  · rfl
  · rfl
  · rfl
  · cases h

/-- The set of direct labels at which the flow f has value 1. -/
def directBits (f : Flow n R s) (e : Label n s) := decide (f (direct e.1 e.2.1 e.2.2) = 1)

/-- If f is an integer point of the flow polytope with throughput zero at every
intermediate vertex, then f is the flow of the set of direct labels at which f
has value 1. Conservation and nonnegativity force all edges that meet an
intermediate vertex to have value zero. -/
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

/-- The factor of one direct label e = (j, i, a): −u^a Z_i X_j if the edge is used
and 1 otherwise. -/
def directTerm (X Z : Fin n → QQt) (e : Label n s) (used : Bool) : QQt :=
  if used then -(u ^ e.2.2.val) * (Z e.2.1 * X e.1) else 1

/-- The monomial Z^r X^c of the margins of the flow of D is the product of
Z_i X_j over the labels (j, i, a) in D. A pair (j, i) occurs once for each level
a with (j, i, a) in D. -/
theorem direct_marginMonomial (X Z : Fin n → QQt) (D : Label n s → Bool) :
    marginMonomial X Z (margins (directFlow D : Flow n R s)) =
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
  unfold marginMonomial
  simp only [hr, hc, hp, Fintype.prod_prod_type]
  rw [prod_comm (s := (univ : Finset (Fin n))), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by split <;> simp_all only [one_mul]

/-- For the flow of a set D of direct labels, the edge and block weight of the
empty word times the monomial of the margins is the product, over all direct
labels e = (j, i, a), of −u^a Z_i X_j if e ∈ D and of 1 otherwise
(`MacdonaldFlow.directTerm`). The empty word has no block factors. -/
theorem direct_weight (X Z : Fin n → QQt) (D : Label n s → Bool) :
    wordWeight ⊥ (directFlow D : Flow n R s) *
      marginMonomial X Z (margins (directFlow D : Flow n R s)) =
      ∏ e, directTerm X Z e (D e) := by
  have hz : (⊥ : YoungDiagram).length = 0 :=
    Nat.eq_zero_of_le_zero ((length_le_size _).trans MacCongruence.size_bot'.le)
  rw [direct_marginMonomial, wordWeight, ite_eq_left (fun a _ => directFlow_zero D a), hz,
    range_zero, prod_empty, mul_one]
  simp only [Fintype.prod_sum_type, directFlow, edgeWeight, ite_true, prod_const_one, one_mul]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rcases e with ⟨j, i, a⟩
  by_cases h : D (j, i, a) = true <;> simp [directTerm, h]

/-- For all n, R and s, the sum over the integer points of the flow polytope of
the edge and block weight of the empty word times Z^r X^c equals
∏_{i,j} ∏_{p<s} (1 − u^p Z_i X_j). Only the flows of sets of direct labels have
nonzero weight. -/
theorem empty_word_marginMonomial (X Z : Fin n → QQt) (R s : ℕ) :
    latticeSum (fun f : Flow n R s => wordWeight ⊥ f * marginMonomial X Z (margins f)) =
      ∏ i, ∏ j, ∏ p ∈ range s, (1 - u ^ p * (Z i * X j)) := by
  classical
  let S := (flows n R s).filter fun f => ∀ a : Fin R, throughput f a = 0
  let v (f : Flow n R s) := wordWeight ⊥ f * marginMonomial X Z (margins f)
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

/-- The cleared word identity holds for the empty word, for all ν, λ, R and s. -/
theorem clearedWordIdentity_empty (ν lam : YoungDiagram) (R s : ℕ) :
    ClearedWordIdentity ν lam R s ⊥ := by
  have hw : (⊥ : YoungDiagram).rowLens = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_rowLens]
    exact Nat.eq_zero_of_le_zero ((length_le_size _).trans MacCongruence.size_bot'.le)
  rw [ClearedWordIdentity, wordSum, empty_word_marginMonomial, hw, shiftSum]
  simp [clearedProduct, clearedBox, Nat.Ico_zero_eq_range]

section Width

variable {ν lam σ ρ κ : YoungDiagram}

/-- If ν ⊆ σ ⊆ ρ ⊆ λ and ρ/σ is a horizontal strip of size d, then d is at most
the number of columns of λ that meet λ/ν. The cells of ρ/σ lie in distinct
columns, and each of these columns meets λ/ν. -/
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

/-- If ν ⊆ σ and the horizontal fibre sum (`MacdonaldFlow.horizontalFibre`) for
the list w starting at σ with the record D is nonzero, then σ ⊆ λ and every
entry of w is at most the number of columns of λ that meet λ/ν. -/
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

/-- If some row of κ is longer than the number of columns of λ that meet λ/ν, then
the Pieri sum of κ is zero. -/
theorem pieriSum_width (k R s : ℕ) (hw : ¬ ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) :
    pieriSum ν lam k R s κ = 0 := by
  classical
  unfold pieriSum latticeSum pieriWeight
  refine sum_eq_zero fun f _ => mul_eq_zero_of_right _ (sum_eq_zero fun σ hσ => ?_)
  have hν : ν ≤ σ := (mem_filter.mp hσ).2.1
  by_contra hn
  exact hw (fibre_width _ _ _ _ hν (right_ne_zero_of_mul hn)).2

/-- If some row of κ is longer than the number of columns of λ that meet λ/ν, then
the cleared numerator of κ is zero, since the block weight of that row is zero
for every flow. -/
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

/-- If some entry of the list w is larger than n, then the shift sum for w is zero:
a difference operator of degree d > n sums over the d-element subsets of n
columns, and there are none. -/
theorem shiftSum_width (X : Fin n → QQt) (F : (Fin n → ℕ) → QQt)
    (w : List ℕ) (a : Fin n → ℕ) (hw : ¬ ∀ d ∈ w, d ≤ n) :
    shiftSum X F w a = 0 := by
  induction w generalizing a with
  | nil => simp at hw
  | cons d w ih =>
    rw [shiftSum]
    refine sum_eq_zero fun I hI => ?_
    have hd : d ≤ n := by
      rw [← (mem_powersetCard.mp hI).2]
      simpa using card_le_univ I
    have ht : ¬ ∀ b ∈ w, b ≤ n := by
      intro h
      exact hw (by simpa using And.intro hd h)
    rw [ih _ ht, mul_zero]

/-- If some row of κ is longer than the number of columns of λ that meet λ/ν, then
the cleared word identity and the strip shift identity both hold for κ, since
all the terms in them are zero. -/
theorem comparisons_width (k R s : ℕ) (hw : ¬ ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) :
    ClearedWordIdentity ν lam R s κ ∧ StripShiftIdentity ν lam k R s κ := by
  unfold ClearedWordIdentity StripShiftIdentity
  rw [pieriSum_width k R s hw, wordSum_width R s hw,
    shiftSum_width _ _ _ _ hw, shiftSum_width _ _ _ _ hw, mul_zero]
  exact ⟨rfl, rfl⟩

end Width

/-- The word comparisons for words whose rows have length at most n. Assume μ is
nonempty, |μ| + |ν| = |λ|, ν ⊆ λ and there is no excess overlap at level μ′₂.
Then for every word κ with |κ| ≤ |μ| − ℓ(μ), at most μ′₂ rows, nonzero input
weight and every row of length at most n, the strip shift identity holds, and the
cleared word identity holds if κ is nonempty. `MacdonaldFlow.fittingClearedWords`
and `MacdonaldFlow.fittingWordComparisons_iff` prove this for every P and every
triple. -/
def FittingWordComparisons (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  0 < μ.length → μ.size + ν.size = lam.size → ν ≤ lam → ¬ ExcessOverlap ν lam (μ.colLen 1) →
    ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      (∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) →
      (κ ≠ ⊥ → ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ) ∧
      StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ

/-- If P is a Macdonald family and `MacdonaldFlow.FittingWordComparisons` holds
for the triple, then G_T equals the flow pairing (`MacdonaldFlow.flowPairing`).
The empty word and
the words with a row longer than n are covered by
`MacdonaldFlow.clearedWordIdentity_empty` and `MacdonaldFlow.comparisons_width`.
The strip shift and cleared word identities are proved in
`MacdonaldFlowStripShift` and `MacdonaldFlowKernelClearing`, and
`MacdonaldFlow.macPair_eq_flowPairing` states the formula without the
hypothesis. -/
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
