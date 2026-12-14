import StanleyConj.MacdonaldFlowKernelSubset

/-!
# Averaging over the active positions

The positive-throughput transform subtracts the unused position
from the full constant term. Thus k full positions expand over
subsets of k positions. Grouping by the active count proves the
binomial average in `fd31fdf:notes/bdd_kernel_flows.md`, §1, (1),
and identifies the resulting block with an elementary shift.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {ι : Type*} [DecidableEq ι]

/-- Each position must have positive throughput. The term −1 removes
the unique possibility that all incident edges have flow zero. -/
def active (x : ι → QQt) (f : Finset ι → QQt) : ℕ → Finset ι → QQt
  | 0, S => f S
  | k+1, S => (z ^ S.card - 1) * active x f k S +
      ∑ i ∈ S, eta * residue z x S i * active x f k (S.erase i)

/-- Sum a function of the number of active positions over every subset
of d positions. -/
def binomial (d : ℕ) (f : ℕ → QQt) : QQt :=
  ∑ h ∈ range (d+1), (d.choose h : QQt) * f h

/-- The last position may be absent or present. -/
theorem binomial_succ (d : ℕ) (f : ℕ → QQt) :
    binomial (d+1) f = binomial d f + binomial d (fun h => f (h+1)) := by
  have he (n : ℕ) (g : ℕ → QQt) :
      binomial n g = ∑ I ∈ (range n).powerset, g I.card := by
    rw [sum_powerset_apply_card g]
    simp only [card_range, nsmul_eq_mul, binomial]
  rw [he, he, he, range_add_one, sum_powerset_insert (notMem_range_self)]
  congr 1
  refine sum_congr rfl fun I hi => ?_
  rw [card_insert_of_notMem (fun h => notMem_range_self (mem_powerset.mp hi h))]

/-- The transfer of d positions with prescribed weight w at each
active count. -/
def marked (x : ι → QQt) (f : Finset ι → QQt) (w : ℕ → QQt) (d : ℕ) (S : Finset ι) : QQt :=
  binomial d fun h => w h * active x f h S

/-- Deleting the first position preserves the active count if all its
edges vanish. Otherwise the remainder uses the next weight. -/
theorem marked_succ (x : ι → QQt) (f : Finset ι → QQt) (w : ℕ → QQt)
    (d : ℕ) (S : Finset ι) :
    marked x f w (d+1) S = marked x f w d S +
      ((z ^ S.card - 1) * marked x f (fun h => w (h+1)) d S +
        ∑ i ∈ S, eta * residue z x S i * marked x f (fun h => w (h+1)) d (S.erase i)) := by
  rw [marked, binomial_succ]
  apply congrArg (_ + ·)
  simp only [marked, binomial, mul_sum]
  rw [sum_comm (s := S), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [active, mul_add, mul_add, mul_sum, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

/-- Summing over all possible active subsets gives the full transform. -/
theorem positions_eq (x : ι → QQt) (f : Finset ι → QQt) (k : ℕ) (S : Finset ι) :
    positions x f k S = marked x f (fun _ => 1) k S := by
  induction k generalizing S with
  | zero => simp [positions, marked, binomial, active]
  | succ k ih =>
    rw [positions, marked_succ]
    simp only [ih]
    ring

/-- Formula (1) after multiplying by the number of placements of h
active positions. Each retained k-subset contributes its inverse
coefficient once for each placement within that subset. -/
theorem blockWeight_mul {h d n : ℕ} (hd : d ≤ n) (hh : h ≤ d) :
    (d.choose h : QQt) * blockWeight n d h =
      (z ^ (n*d - (d+1).choose 2))⁻¹ *
        ∑ k ∈ Icc h d, inverseCoeff n d k * (k.choose h : QQt) := by
  have hn : (d.choose h : QQt) ≠ 0 := by exact_mod_cast (Nat.choose_pos hh).ne'
  rw [blockWeight, ite_eq_left hd, ← mul_assoc, mul_div_cancel₀ _ hn]
  apply congrArg ((z ^ (n*d - (d+1).choose 2))⁻¹ * ·)
  refine sum_congr rfl fun k _ => ?_
  unfold inverseCoeff
  ring

/-- Summing the block weights with the exact active counts implements
the scaled inverse transform of the constant terms. -/
theorem marked_block {n d : ℕ} (hd : d ≤ n) (x : ι → QQt) (f : Finset ι → QQt) (S : Finset ι) :
    marked x f (blockWeight n d) d S = (z ^ (n*d - (d+1).choose 2))⁻¹ *
      invertBlock n d (fun k => positions x f k S) := by
  simp only [marked, binomial]
  calc
    _ = (z ^ (n*d - (d+1).choose 2))⁻¹ * ∑ h ∈ range (d+1),
        ∑ k ∈ Icc h d, inverseCoeff n d k * ((k.choose h : QQt) * active x f h S) := by
      rw [mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [← mul_assoc, blockWeight_mul hd (Nat.le_of_lt_succ (mem_range.mp hh)),
        mul_assoc, sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      apply congrArg ((z ^ (n*d - (d+1).choose 2))⁻¹ * ·)
      simp only [invertBlock, positions_eq, marked, binomial, one_mul, mul_sum]
      refine sum_comm' fun h k => ?_
      simp only [mem_range, mem_Icc]
      omega

/-- For distinct nonzero shifted letters u^(aᵢ) Xᵢ, the weighted sum over
activity patterns of d positions acts by the elementary shift of
degree d. The marked expression tracks the available letters, so
its complement is the subset I on which the terminal function is
evaluated. `blockWeight` inverts the binomial average over active
positions. When d > n, both the block weight and the sum over
d-element subsets vanish. -/
theorem marked_shift {n : ℕ} (X : Fin n → QQt) (a : Fin n → ℕ)
    (hx : Function.Injective (fun i => u ^ a i * X i)) (hn : ∀ i, u ^ a i * X i ≠ 0)
    (d : ℕ) (f : Finset (Fin n) → QQt) :
    marked (fun i => u ^ a i * X i) (fun S => f Sᶜ) (blockWeight n d) d univ =
      ∑ I ∈ univ.powersetCard d, shiftCoeff X a I * f I := by
  by_cases hd : d ≤ n
  · rw [marked_block hd, elementary_shift X a hx hn hd f]
  have he : (univ : Finset (Fin n)).powersetCard d = ∅ := by
    ext I
    simp only [mem_powersetCard, notMem_empty, iff_false]
    rintro ⟨_,h⟩
    apply hd
    rw [← h]
    simpa using card_le_univ I
  simp [he, marked, binomial, blockWeight, hd]
end MacdonaldFlow.Kernel
