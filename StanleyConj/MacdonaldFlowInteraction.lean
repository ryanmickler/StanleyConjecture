import StanleyConj.MacdonaldFlowEuler

/-!
# The records of the interaction factor and the endpoint factor

This module computes, in the additive records of `MacdonaldFlowEuler`, the
records of the interaction factor A, of the corrections and of the endpoint
factor E_s := (B/A) C_{h,s}. The main result
(`MacdonaldFlow.Cone.Character.record_endpointFactor`) is the virtual character (9)
of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4: if E_s ≠ 0,
the record of E_s plus the Euler record of the multiset D_s of direct-slot
weights equals the record of B minus the record of A plus the record of
T_0 − T_0/β. It holds also when some direct slot has weight one and its
factor vanishes, since those slots are recorded on both sides. It is a step in the proof of the
endpoint identity (8), `MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`.

## Notation

* The record of x in ℚ(q, t) (`record`) and the Euler record of a multiset
  of weights (`euler`), the sum of the records of the factors 1 − w, are
  those of `MacdonaldFlowEuler`. The record of a virtual character
  χ = Σ c_w w of plane weights is Σ c_w · (record of 1 − w), the image of χ
  under the function F = `bin` of `MacdonaldFlowCharacter`.
* For the i-th growing column, b_i is its column index, V_i and L_i its lengths
  in ν and λ, and h_i := L_i − V_i. Further u := t⁻¹, β := q/t, and a cell
  (r, c) has weight wt(r, c) := q^c u^r.
* Z_i := q^{b_i+1} u^{V_i+1} and X_j := q^{−b_j} u^{−L_j} are the physical nodes. The
  direct slot (i, j, p) has weight m_{ijp} := u^p Z_i X_j, and D_s
  (`MacdonaldFlow.Cone.directWeights`) is the multiset of the m_{ijp} with p < s.
* F_b(d) := ∏_{p < d} (1 − β v_p)/((1 − v_p) β) with v_p := q^b t^{p+1}
  (`MacdonaldFlow.endpointF`), and
  A := ∏_{i < j} β^{h_i} F_{b_j−b_i}(L_i − L_j)/F_{b_j−b_i}(V_i − V_j)
  (`MacdonaldFlow.endpointA`). B is the reversed hook product
  (`MacdonaldFlow.endpointB`).
* For a source column of height h, s levels and v := Z_i X_j, the correction
  (`MacdonaldFlow.correction`) is
  ∏_{s ≤ p < h} (1 − u^p v) divided by ∏_{p < h} (1 − u^p v/β) · ∏_{h ≤ p < s} (1 − u^p v).
  E_s (`MacdonaldFlow.endpointFactor`) is B/A times the corrections for all sinks i
  and sources j with h = h_j.
* T_0 is the multiset of the m_{ijp} with p < h_j, and `fullSum` computes
  the record of the virtual character T_0 − T_0/β. D is the character of the
  endomorphisms of the skew module W := I_ν/I_λ, and qD and βD are its twists
  by q and β (`MacdonaldFlow.Cone.endWeights`).

## Main results

* `MacdonaldFlow.Cone.Character.record_endpointA`: if A ≠ 0, the record of A is
  the sum over i < j of the record of 𝒜_{ij} plus h_j times the record of β.
* `MacdonaldFlow.Cone.Character.record_correction`: if the correction is nonzero,
  its record plus Σ_{p < s} of the records of 1 − u^p v is
  Σ_{p < h} of the records of (1 − u^p v) minus those of (1 − u^p v/β).
* `MacdonaldFlow.Cone.Character.record_endpointFactor`: the identity (9) for E_s.
* `MacdonaldFlow.Cone.Character.euler_endChange`: the Euler record of qD minus
  that of βD is the record of the virtual character qD − βD, computed cell
  by cell.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, "The exact
endpoint identity", paragraph "Binomials as characters" and equation (9).
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


variable {ν lam : YoungDiagram}

/-- If F_b(d) ≠ 0, its record is the record of the virtual character
𝒜_b(d) := (β − 1) q^b Σ_{1 ≤ r ≤ d} u^{−r}
(`MacdonaldFlow.Cone.Character.interaction`) minus d times the record of β.
Each of the d factors has one factor β in its denominator. -/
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

/-- If A ≠ 0, its record is the sum over the pairs i < j of growing columns of the
record of the virtual character
𝒜_{ij} := 𝒜_{b_j−b_i}(L_i − L_j) − 𝒜_{b_j−b_i}(V_i − V_j)
(`MacdonaldFlow.Cone.Character.interactionChange`) plus h_j times the record
of β. The powers β^{h_i} and the denominators of the two factors F
leave β^{h_j} for each pair. -/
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

/-- If the correction for height h, s levels and node product v is nonzero, its
record plus the sum over p < s of the records of 1 − u^p v equals the sum over
p < h of the record of 1 − u^p v minus the record of 1 − u^p v/β. The levels
p < min(h, s) appear on both sides, and none of their factors is inverted, so a
zero factor at such a level is allowed. -/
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

/-- For growing columns i, j and a level p, the record of 1 − u^p Z_i X_j is the
record of 1 − q^{1+b_i−b_j} u^{V_i−L_j+1+p}, the binomial of the weight
m_{ijp}. -/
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

/-- For growing columns i, j and a level p, the record of 1 − u^p Z_i X_j/β is the
record of 1 − q^{b_i−b_j} u^{V_i−L_j+p}, the binomial of m_{ijp}/β. -/
theorem record_normalized (ν lam : YoungDiagram) (i j : Fin (growingColumns ν lam)) (p : ℕ) :
    record (1 - u ^ p * (Znode ν lam i * Xnode ν lam j) / beta) =
    bin (-((column ν lam j : ℤ) - column ν lam i))
      ((ν.colLen (column ν lam i) : ℤ) - lam.colLen (column ν lam j) + p) := by
  rw [normalized_node, bin, neg_sub, u, inv_zpow, ← zpow_neg]
  rw [show -((ν.colLen (column ν lam i) : ℤ) - lam.colLen (column ν lam j) + p) =
    lam.colLen (column ν lam j) - (ν.colLen (column ν lam i) : ℤ) - p by omega]

/-- The Euler record of D_s is the sum over sinks i, sources j and levels p < s
of the records of 1 − u^p Z_i X_j. Multiplicities agree, including for slots
of weight one. -/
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

/-- If E_s ≠ 0, the record of E_s plus the Euler record of D_s equals the record
of B minus the record of A plus the record of the virtual character
T_0 − T_0/β. This is the virtual
character (9) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`,
§4. It holds when some m_{ijp} = 1, since the slots at levels p < min(h_j, s) are
recorded on both sides. -/
theorem record_endpointFactor {s : ℕ} (he : endpointFactor ν lam s ≠ 0) :
    record (endpointFactor ν lam s) + euler (directWeights ν lam s) =
      record (endpointB ν lam) - record (endpointA ν lam) + fullSum bin ν lam := by
  unfold endpointFactor at he ⊢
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

/-- The Euler record of qD minus that of βD is the sum over ordered pairs (a, b)
of cells of λ/ν of the records of 1 − q wt(a)/wt(b) minus those of
1 − β wt(a)/wt(b) (`MacdonaldFlow.Cone.Character.endChange`). -/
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
