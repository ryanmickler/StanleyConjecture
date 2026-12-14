import StanleyConj.MacdonaldFlowKernelVertex

/-!
# Transport of a finite constant term calculation

The contributions of the earlier blocks are linear in the supplied
target coefficient. When one more vertex is included, it may or may
not have positive throughput. The two linear maps allow its block
weight to be updated only in the positive case.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E ι α : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq ι] {v : V} {m : ℕ} {d : V → ℕ} {A B : Finset E}
    {p : E → Option V} {t : E → V} {Q : E → PowerSeries QQt}

/-- Pull a sum of rows through a linear combination of previous states.
Here a positive row means a nonzero assignment, since every edge in
the row has the same source. -/
theorem prefixSum_linear (hd : Disjoint A B)
    (hp : ∀ e ∈ B, p e = some v) (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e))
    (w : (E → ℕ) → QQt) (W : ℕ → (E → ℕ) → QQt)
    (hw : ∀ a ∈ box A m, ∀ b ∈ box B m, w (a+b) = W (∑ e, b e) a)
    (P : α → V → PowerSeries QQt) (L : ℕ → (α → QQt) →ₗ[QQt] QQt)
    (hprev : ∀ b ∈ box B m, incoming t b ≤ d →
      prefixSum p t Q A m (W (∑ e, b e)) (earlier t v d b) =
        L (∑ e, b e) (fun r => extract (P r) (earlier t v d b))) :
    prefixSum p t Q (A ∪ B) m w d =
      ∑ b ∈ box B m, L (∑ e, b e) (fun r => rowValue t Q (P r) v d b B) := by
  rw [prefixSum_split Q hd hp ht w W hw]
  refine sum_congr rfl fun b hb => ?_
  by_cases h : incoming t b ≤ d
  · rw [ite_eq_left h, hprev b hb h, ← smul_eq_mul, ← map_smul]
    congr 1
    funext r
    simp only [rowValue, h, ite_true, Pi.smul_apply, smul_eq_mul]
  · simp only [rowValue, h, ite_false, mul_zero]
    exact (map_zero _).symm

/-- Evaluate the next vertex of a graph already expressed as a
linear combination of independent target series. The zero assignment
uses L₀, and every positive assignment uses L₁. -/
theorem prefixSum_transfer (hd : Disjoint A B)
    (hp : ∀ e ∈ B, p e = some v) (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e))
    (w : (E → ℕ) → QQt) (W : ℕ → (E → ℕ) → QQt)
    (hw : ∀ a ∈ box A m, ∀ b ∈ box B m, w (a+b) = W (∑ e, b e) a)
    (P : α → V → PowerSeries QQt) (L₀ L₁ : (α → QQt) →ₗ[QQt] QQt)
    (hprev : ∀ b ∈ box B m, incoming t b ≤ d →
      prefixSum p t Q A m (W (∑ e, b e)) (earlier t v d b) =
        (if (∑ e, b e) = 0 then L₀ else L₁) (fun r => extract (P r) (earlier t v d b)))
    (x : α → ι → QQt) (hx : ∀ r, Function.Injective (x r)) (hn : ∀ r i, x r i ≠ 0)
    (S : α → Finset ι) (hP : ∀ r, P r v = source z (x r) (S r))
    (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1) (hv : d v = 0) (hm : ∀ j, d j ≤ m) :
    prefixSum p t Q (A ∪ B) m w d =
      L₀ (fun r => extract (P r) d) +
      L₁ (fun r => (z ^ (S r).card - 1) * extract (P r) d +
        ∑ i ∈ S r, eta * residue z (x r) (S r) i * emit t B Q (P r) d (x r i)) := by
  have hz : (0 : E → ℕ) ∈ box B m := mem_box.mpr (by simp)
  rw [prefixSum_linear hd hp ht w W hw P (fun k => if k = 0 then L₀ else L₁) hprev,
    ← add_sum_erase _ _ hz]
  congr 1
  · simp only [Pi.zero_apply, sum_const_zero, ite_true, rowValue_zero hQ]
  · have he : (fun r => (z ^ (S r).card - 1) * extract (P r) d +
        ∑ i ∈ S r, eta * residue z (x r) (S r) i * emit t B Q (P r) d (x r i)) =
        ∑ b ∈ (box B m).erase 0, fun r => rowValue t Q (P r) v d b B := by
      funext r
      rw [Finset.sum_apply]
      exact (rowValue_active (hx r) (hn r) (S r) (hP r) hQ
        (fun e h he => ht e h e (mem_union_right _ h) ((hp e h).trans (by rw [he]))) hv hm).symm
    rw [he, map_sum]
    refine sum_congr rfl fun b hb => ?_
    have hh : (∑ e, b e) ≠ 0 := by
      intro h
      exact (mem_erase.mp hb).1 (funext fun e => (sum_eq_zero_iff_of_nonneg
        (fun j _ => Nat.zero_le (b j))).mp h e (mem_univ _))
    rw [ite_eq_right hh]
end MacdonaldFlow.Kernel
