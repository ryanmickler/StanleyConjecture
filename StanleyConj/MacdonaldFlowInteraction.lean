import StanleyConj.MacdonaldFlowEuler

/-!
# The interaction and physical correction as Euler factors

We compute the terms of (9) in `879bab1:notes/macdonald_flow_tangent_cone.md`,
§4. Shared levels are cancelled in the exponent sums. Only the factors
already present in the reduced physical prefactor have to be nonzero.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


variable {ν lam : YoungDiagram}

/-- A two-column interaction has a β denominator at each level. -/
theorem record_endpointF {b d : ℕ} (hf : endpointF b d ≠ 0) :
    record (endpointF b d) = interaction bin b d - d • record beta := by
  unfold endpointF at hf ⊢
  rw [record_prod hf, interaction]
  have he : d • record beta = ∑ _ ∈ range d, record beta := by simp
  rw [he, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hn := prod_ne_zero_iff.mp hf p hp
  dsimp only at hn ⊢
  rw [record_div hn, record_div (div_ne_zero_iff.mp hn).1]
  have heq : beta * (macQ ^ b * macT ^ (p+1)) = macQ ^ (b+1) * macT ^ p := by
    unfold beta
    have ht := macT_ne_zero
    rw [pow_succ, pow_succ]
    field_simp
  rw [heq, bin, bin, u, inv_zpow, inv_zpow, zero_sub, zpow_neg, inv_inv, zpow_natCast,
    show -1 - (p : ℤ) = -(↑(p+1) : ℤ) by omega, zpow_neg, inv_inv, zpow_natCast,
    show (b : ℤ) + 1 = ↑(b+1) by omega, zpow_natCast, zpow_natCast]

/-- Summing the interaction terms in A leaves a power of β given by the
height of the later column of each pair. -/
theorem record_endpointA (ha : endpointA ν lam ≠ 0) :
    record (endpointA ν lam) = ∑ i, ∑ j with i < j,
      (interactionChange bin ν lam (column ν lam i) (column ν lam j) +
        height ν lam j • record beta) := by
  unfold endpointA at ha ⊢
  rw [record_prod ha]
  refine sum_congr rfl fun i hi => ?_
  have hn := prod_ne_zero_iff.mp ha i hi
  rw [record_prod hn]
  refine sum_congr rfl fun j hj => ?_
  have he := prod_ne_zero_iff.mp hn j hj
  dsimp only at he ⊢
  have h₁ := (div_ne_zero_iff.mp he).1
  have h₂ := (div_ne_zero_iff.mp he).2
  have ht := (column ν lam).strictMono (mem_filter.mp hj).2
  have hv := ν.colLen_anti _ _ ht.le
  have hl := lam.colLen_anti _ _ ht.le
  have hi' := column_grows ν lam i
  have hj' := column_grows ν lam j
  rw [record_div he, record_mul h₁, record_pow (show beta ≠ 0 from div_ne_zero macQ_ne_zero macT_ne_zero),
    record_endpointF (right_ne_zero_of_mul h₁), record_endpointF h₂,
    Nat.cast_sub ht.le, interactionChange]
  unfold height
  simp only [← natCast_zsmul, Nat.cast_sub hv, Nat.cast_sub hl,
    Nat.cast_sub hi'.le, Nat.cast_sub hj'.le]
  module

/-- The shared levels in the two products give equal summands on the two
sides of this equation. No individual factor is inverted on a shared level. -/
theorem record_correction {h s : ℕ} {v : QQt} (hc : correction h s v ≠ 0) :
    record (correction h s v) + (∑ p ∈ range s, record (1 - u ^ p * v)) =
      ∑ p ∈ range h, (record (1 - u ^ p * v) - record (1 - u ^ p * v / beta)) := by
  unfold correction at hc ⊢
  obtain ⟨hx, hy⟩ := div_ne_zero_iff.mp hc
  rw [record_div hc, record_prod hx, record_mul hy, record_prod (left_ne_zero_of_mul hy),
    record_prod (right_ne_zero_of_mul hy), sum_sub_distrib]
  rcases le_total s h with hs | hs
  · rw [Ico_eq_empty_of_le hs, sum_empty, sum_Ico_eq_sub _ hs]
    abel
  · rw [Ico_eq_empty_of_le hs, sum_empty, sum_Ico_eq_sub _ hs]
    abel

/-- The exponents of a direct slot give the binomial at level p in one
physical box, with the β shift included. -/
theorem record_slot (ν lam : YoungDiagram) (i j : Fin (growingColumns ν lam)) (p : ℕ) :
    record (1 - u ^ p * (Znode ν lam i * Xnode ν lam j)) =
    bin (1 - ((column ν lam j : ℤ) - column ν lam i))
      ((ν.colLen (column ν lam i) : ℤ) - lam.colLen (column ν lam j) + 1 + p) := by
  rw [← show macQ ^ (directWeight ν lam (j,i,Fin.last p)) .e1 *
        macT⁻¹ ^ (directWeight ν lam (j,i,Fin.last p)) .e2 =
        u ^ p * (Znode ν lam i * Xnode ν lam j) from directWeight_eval ν lam i j (Fin.last p)]
  simp only [bin, directWeight, wt2, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show TBasis.e1 ≠ .e2 by decide),
    Finsupp.single_eq_of_ne (show TBasis.e2 ≠ .e1 by decide), add_zero, zero_add, Fin.val_last,
    u, show 1 - ((column ν lam j : ℤ) - column ν lam i) =
      1 + (column ν lam i : ℤ) - column ν lam j by omega]

/-- The normalized binomial is the direct character divided by β. -/
theorem record_normalized (ν lam : YoungDiagram) (i j : Fin (growingColumns ν lam)) (p : ℕ) :
    record (1 - u ^ p * (Znode ν lam i * Xnode ν lam j) / beta) =
    bin (-((column ν lam j : ℤ) - column ν lam i))
      ((ν.colLen (column ν lam i) : ℤ) - lam.colLen (column ν lam j) + p) := by
  rw [normalized_node, bin, neg_sub, u, inv_zpow, ← zpow_neg]
  rw [show -((ν.colLen (column ν lam i) : ℤ) - lam.colLen (column ν lam j) + p) =
    lam.colLen (column ν lam j) - (ν.colLen (column ν lam i) : ℤ) - p by omega]

/-- The multiset expression for the direct character has the same
multiplicities as the physical slot products, including at weight one. -/
theorem euler_direct (ν lam : YoungDiagram) (s : ℕ) :
    euler (directWeights ν lam s) =
      ∑ i, ∑ j, ∑ p ∈ range s, record (1 - u ^ p * (Znode ν lam i * Xnode ν lam j)) := by
  rw [directWeights, euler_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun p => record (1 - u ^ p * (Znode ν lam i * Xnode ν lam j))) s]
  refine sum_congr rfl fun p _ => ?_
  rw [bin, u, directWeight_eval]
  rfl

/-- The full correction plus the direct weights equals the untruncated
column term. This equality is valid at overlaps, since the potentially
trivial shared slots are recorded on both sides. -/
theorem record_prefactor {s : ℕ} (he : prefactor ν lam s ≠ 0) :
    record (prefactor ν lam s) + euler (directWeights ν lam s) =
      record (endpointB ν lam) - record (endpointA ν lam) + fullSum bin ν lam := by
  unfold prefactor at he ⊢
  have hf := right_ne_zero_of_mul he
  rw [record_mul he, record_div (left_ne_zero_of_mul he), record_prod hf, euler_direct,
    add_assoc, ← sum_add_distrib, fullSum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hn := prod_ne_zero_iff.mp hf i hi
  rw [record_prod hn, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [record_correction (prod_ne_zero_iff.mp hn j hj)]
  simp_rw [record_slot, record_normalized]
  rfl

/-- The two twists of the endomorphism weights are exactly the two
terms in the double sum over skew cells. -/
theorem euler_endChange (ν lam : YoungDiagram) :
    euler (endWeights ν lam (wt2 1 0)) - euler (endWeights ν lam (wt2 1 1)) =
      endChange bin ν lam := by
  rw [endWeights, endWeights, euler_map, euler_map, sum_product, sum_product,
    ← sum_sub_distrib, endChange]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [cellWt, wt2, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show TBasis.e1 ≠ .e2 by decide),
    Finsupp.single_eq_of_ne (show TBasis.e2 ≠ .e1 by decide), add_zero, zero_add,
    show 1 - ((b.2 : ℤ)-a.2) = 1 + (a.2 : ℤ)-b.2 by omega,
    show (a.1 : ℤ)-b.1 + 1 = 1 + (a.1 : ℤ)-b.1 by omega]
end MacdonaldFlow.Cone.Character
