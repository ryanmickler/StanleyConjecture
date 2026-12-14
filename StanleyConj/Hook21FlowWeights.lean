import StanleyConj.Hook21FlowMeszaros
import StanleyConj.MacdonaldFlowKernelInversion
import StanleyConj.Hook21BddPieri

/-!
# The two word weights on the hook polytope

This module takes the hook μ = (2,1^k) as the first input; the project's main
convention takes ν = (2,1^k). Then R = s = 1, the flow polytope is 𝒫_{n,1,1} with n
growing columns, and the words of the first-column expansion are the empty word ∅ and
the one-box word (1). We compute the word weights ω_κ (`MacdonaldFlow.wordWeight`) at
the flow assembled from a direct mask P and through margins m = (r, c) in Mickler's
cone ∇ₙ (nonnegative entries with ∑ r_i = ∑ c_j). Let v(m) be the number of positive
entries of m (`occupied`). Then ω_∅ is (−1)^{|P|} when v(m) = 0 and zero otherwise,
and ω_{(1)} = (−1)^{|P|} β^{n−1} Σₙ(v(m)). These are the normalized weights of
Mickler's master sum and lattice factor (`def:master`, `def:gfrak`), with both
contributions at zero through flow. The comparison is ours.

**Notation.** B := t/q (`MacdonaldFlow.z`), β := q/t (`MacdonaldFlow.beta`) and
η := 1 − t/q (`MacdonaldFlow.eta`). The weight Σₙ has Σₙ(0) := (1 − Bⁿ)/η = [n]_{t/q} and
Σₙ(h) := η^{h−1} for h > 0 (`sigma`). L_{n,d,h} is the block weight
(`MacdonaldFlow.blockWeight`) and ε_κ(e, b) the edge weight (`MacdonaldFlow.edgeWeight`).

**Sources.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
commit `340f07f6`), `def:master` and `def:gfrak`. See also
`notes/inprogress/macdonald_flow_polytope/hook_resolution.md`, (7), where k is the
size of the hook: k there is k + 2 here.
-/

noncomputable section
open Finset YoungDiagram SymFun UnionCorr

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- The parameter η = 1 − t/q is nonzero in ℚ(q,t). -/
theorem eta_ne : eta ≠ 0 := by simpa [eta] using Kernel.one_sub_z_ne (a := 1) one_pos

/-- The one-box diagram (1) has size one, one row, and a bottom row of length one. -/
theorem oneBox_data : (rect 1 1).size = 1 ∧ (rect 1 1).length = 1 ∧
    (rect 1 1).rowLen 0 = 1 := by
  simp [PairForm.size_rect, YoungDiagram.length,colLen_zero_rect_one,rowLen_rect]

/-- The empty diagram has no rows. -/
theorem length_empty : (⊥ : YoungDiagram).length = 0 :=
  Nat.eq_zero_of_le_zero ((length_le_size _).trans MacCongruence.size_bot'.le)

/-- For m = (r, c) in ∇ₙ, v(m) = 0 exactly when the total through flow ∑ r_i is zero. -/
theorem occupied_zero_iff {m : Margins n} (hm : InCone m) :
    occupied m = 0 ↔ ∑ i, m.1 i = 0 := by
  rw [occupied,Nat.add_eq_zero_iff,card_eq_zero,card_eq_zero,
    filter_eq_empty_iff,filter_eq_empty_iff]
  simp only [mem_univ,true_implies,not_lt]
  constructor
  · intro h
    exact le_antisymm (sum_nonpos fun i _ => @h.1 i) (sum_nonneg fun i _ => hm.1 i)
  · intro h
    have hs := hm.2.2.symm.trans h
    exact ⟨fun i => (single_le_sum (fun j _ => hm.1 j) (mem_univ i)).trans_eq h,
      fun i => (single_le_sum (fun j _ => hm.2.1 j) (mem_univ i)).trans_eq hs⟩

/-- For a vector v with nonnegative entries, the product over i of 1 if v_i = 0 and η
otherwise is η raised to the number of positive entries of v. This is the product of
the boundary-edge weights of one list of margins. -/
theorem boundary_weight {v : Fin n → ℤ} (hv : ∀ i, 0 ≤ v i) :
    (∏ i, if v i = 0 then (1 : QQt) else eta) =
      eta ^ (univ.filter (fun i => 0 < v i)).card := by
  rw [prod_ite,prod_const_one,one_mul,prod_const]
  congr 2
  exact filter_congr fun i _ => by have := hv i; omega

/-- Let P be a direct mask and m ∈ ∇ₙ. For every word κ, the product of the edge
weights ε_κ(e, f(e)) over the forward edges e of the flow f assembled from P and m is
(−1)^{|P|} η^{v(m)}. Since R = 1 there are no internal edges. Each occupied direct
edge has weight −1 and each positive boundary edge has weight η. The word weight
applies the block weights and the condition on inactive positions separately. -/
theorem edge_product (P : Finset (Box n)) {m : Margins n} (hm : InCone m)
    (κ : YoungDiagram) :
    (∏ e, edgeWeight κ e (assemble (bits P) m e)) =
      (-1 : QQt)^P.card * eta ^ occupied m := by
  have hd : (∏ j, ∏ i, if bits P (i,j) = 0 then (1 : QQt) else -1) =
      (-1 : QQt)^P.card := by
    rw [prod_comm, ← Fintype.prod_prod_type (f := fun e : Box n =>
      if bits P e = 0 then (1 : QQt) else -1)]
    have ht (e : Box n) : (if bits P e = 0 then (1 : QQt) else -1) =
        (-1 : QQt) ^ (bits P e).toNat := by by_cases h : e ∈ P <;> simp [bits,h]
    simp_rw [ht]
    rw [prod_bits (fun _ => (-1 : QQt)) P, prod_const]
  simp only [Fintype.prod_sum_type]
  simp [Fintype.prod_prod_type, assemble, edgeWeight]
  erw [hd,boundary_weight hm.1,boundary_weight hm.2.1,occupied,pow_add]
  ring

/-- For n > 0 a block of size one with no active position has weight
L_{n,1,0} = β^{n−1} Σₙ(0) = β^{n−1} [n]_{t/q}. -/
theorem block_inactive (hn : 0 < n) :
    blockWeight n 1 0 = beta ^ (n-1) * sigma n eta 0 := by
  have hz : beta = z⁻¹ := by rw [beta,z,inv_div]
  have hc : Icc 0 1 = ({0,1} : Finset ℕ) := by decide
  simp [blockWeight,show 1 ≤ n from hn, hc,phi,sigma,eta,hz]
  ring_nf
  exact Or.inl trivial

/-- For n > 0 a block of size one with one active position has weight
L_{n,1,1} = β^{n−1}/η, independently of the through flow. -/
theorem block_active (hn : 0 < n) :
    blockWeight n 1 1 = beta ^ (n-1) / eta := by
  have hz : beta = z⁻¹ := by rw [beta,z,inv_div]
  simp [blockWeight,show 1 ≤ n from hn,phi,eta,hz,div_eq_mul_inv]

/-- For a direct mask P and m ∈ ∇ₙ, the empty word has weight ω_∅ = (−1)^{|P|} when
v(m) = 0 and ω_∅ = 0 otherwise. -/
theorem empty_word (P : Finset (Box n)) {m : Margins n} (hm : InCone m) :
    wordWeight ⊥ (assemble (bits P) m) =
      (-1 : QQt)^P.card * (if occupied m = 0 then 1 else 0) := by
  rw [wordWeight,edge_product P hm,length_empty, MacCongruence.size_bot']
  simp only [throughput_assemble, Nat.zero_le,forall_const,range_zero,prod_empty,
    mul_one,← occupied_zero_iff hm]
  split <;> simp_all

/-- For n > 0, a direct mask P and m ∈ ∇ₙ, the one-box word has weight

  ω_{(1)} = (−1)^{|P|} β^{n−1} Σₙ(v(m)).

This is the coefficient at the through margins m, before multiplication by the
margin monomial Z^r X^c. The block is inactive when v(m) = 0 (`block_inactive`) and
active otherwise (`block_active`), and the edge weights give (−1)^{|P|} η^{v(m)}
(`edge_product`). -/
theorem oneBox_word (hn : 0 < n) (P : Finset (Box n)) {m : Margins n} (hm : InCone m) :
    wordWeight (rect 1 1) (assemble (bits P) m) =
      (-1 : QQt)^P.card * (beta ^ (n-1) * sigma n eta (occupied m)) := by
  obtain ⟨hs,hl,hr⟩ := oneBox_data
  rw [wordWeight,edge_product P hm,hs,hl,ite_eq_left (fun a ha => by omega),
    prod_range_one,hr]
  have ha : activeCount (rect 1 1) 0 (assemble (bits P) m) =
      if occupied m = 0 then 0 else 1 := by
    have he : 0 < ∑ i, m.1 i ↔ occupied m ≠ 0 := by
      rw [ne_eq,occupied_zero_iff hm]
      have := sum_nonneg (s := univ) fun i _ => hm.1 i
      omega
    simp [activeCount,block,hr,throughput_assemble,he]
    split <;> simp
  rw [ha]
  split
  · rename_i h
    rw [h,pow_zero,block_inactive hn]
    ring
  · rename_i h
    rw [block_active hn,sigma,ite_eq_right h]
    obtain ⟨a,he⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [he,Nat.succ_sub_one,pow_succ]
    field_simp [eta_ne]

end MacdonaldFlow.Hook
