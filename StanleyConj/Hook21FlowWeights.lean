import StanleyConj.Hook21FlowMeszaros
import StanleyConj.MacdonaldFlowKernelInversion
import StanleyConj.Hook21BddPieri

/-!
# The two word weights on the hook polytope

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
`def:master` and `def:gfrak`. We identify the normalized coefficients
with `MacdonaldFlow.wordWeight`, including both zero-through contributions.
See `notes/inprogress/macdonald_flow_polytope/hook_resolution.md`, (7).
-/

noncomputable section
open Finset YoungDiagram SymFun UnionCorr

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- The Mészáros parameter η = 1 − t/q does not vanish in ℚ(q,t). -/
theorem eta_ne : eta ≠ 0 := by simpa [eta] using Kernel.one_sub_z_ne (a := 1) one_pos

/-- Row and column data of the one-box word. -/
theorem oneBox_data : (rect 1 1).size = 1 ∧ (rect 1 1).length = 1 ∧
    (rect 1 1).rowLen 0 = 1 := by
  simp [PairForm.size_rect, YoungDiagram.length,colLen_zero_rect_one,rowLen_rect]

/-- The empty diagram has no rows. -/
theorem length_empty : (⊥ : YoungDiagram).length = 0 :=
  Nat.eq_zero_of_le_zero ((length_le_size _).trans MacCongruence.size_bot'.le)

/-- On a nonnegative pair of balanced margins zero throughput is
equivalent to zero occupied endpoints. -/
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

/-- The boundary edges of one list contribute one η per positive entry. -/
theorem boundary_weight {v : Fin n → ℤ} (hv : ∀ i, 0 ≤ v i) :
    (∏ i, if v i = 0 then (1 : QQt) else eta) =
      eta ^ (univ.filter (fun i => 0 < v i)).card := by
  rw [prod_ite,prod_const_one,one_mul,prod_const]
  congr 2
  exact filter_congr fun i _ => by have := hv i; omega

/-- The product of all individual edge weights is independent of the
word. The separate rule for unused vertices is applied afterwards. -/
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

/-- The one-box block on an unused vertex gives the constant coefficient
β^{n−1}[n]_{t/q}. -/
theorem block_inactive (hn : 0 < n) :
    blockWeight n 1 0 = beta ^ (n-1) * sigma n eta 0 := by
  have hz : beta = z⁻¹ := by rw [beta,z,inv_div]
  have hc : Icc 0 1 = ({0,1} : Finset ℕ) := by decide
  simp [blockWeight,show 1 ≤ n from hn, hc,phi,sigma,eta,hz]
  ring_nf
  exact Or.inl trivial

/-- The active block divides out one η, independently of the throughput. -/
theorem block_active (hn : 0 < n) :
    blockWeight n 1 1 = beta ^ (n-1) / eta := by
  have hz : beta = z⁻¹ := by rw [beta,z,inv_div]
  simp [blockWeight,show 1 ≤ n from hn,phi,eta,hz,div_eq_mul_inv]

/-- The empty word contributes only the direct mask. -/
theorem empty_word (P : Finset (Box n)) {m : Margins n} (hm : InCone m) :
    wordWeight ⊥ (assemble (bits P) m) =
      (-1 : QQt)^P.card * (if occupied m = 0 then 1 else 0) := by
  rw [wordWeight,edge_product P hm,length_empty, MacCongruence.size_bot']
  simp only [throughput_assemble, Nat.zero_le,forall_const,range_zero,prod_empty,
    mul_one,← occupied_zero_iff hm]
  split <;> simp_all

/-- For the one-box word the coefficient is the mask sign times
β^{n−1}Σₕ. This is the unbounded kernel's normalized coefficient at
the through margins, before multiplication by the node monomial. -/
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
