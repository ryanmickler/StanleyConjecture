import StanleyConj.MacdonaldFlowKernelSubset

/-!
# The block weight as an average over active positions

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. This module completes step 1. It shows that a
block of d intermediate vertices, weighted by the block weight
L_{n,d,h}, acts on the source letters as the elementary shift of
degree d (`MacdonaldFlow.Kernel.marked_shift`).

## Notation

Work in ℚ(q,t) (`QQt`) with z := t/q, u := t⁻¹ and η := 1 − z. Let x be
an alphabet, S a finite set of available letters, ρ_S(i) the residue of
`MacdonaldFlowKernelSource` and f a function on finite sets of letters.
A position of a block is *active* if its throughput is positive and
*idle* otherwise. The transform of k active positions (`active`) is

    A_0(S) := f(S),
    A_{k+1}(S) := (z^|S| − 1) A_k(S) + ∑_{i ∈ S} η ρ_S(i) A_k(S ∖ {i}).

It differs from the transform P_k of `positions` by the term −1, which
removes the assignment with flow zero on every edge at the position.
For a weight function w on active counts, the transform of a block of d
positions (`marked`) is

    M_{w,d}(S) := ∑_{h=0}^{d} C(d,h) w(h) A_h(S),

where C(d,h) is the binomial coefficient. It sums over the patterns of
active positions, weighting a pattern with h active positions by w(h).
The block weight L_{n,d,h} (`MacdonaldFlow.blockWeight`) is

    z^(−E(n,d)) / C(d,h) · ∑_{k=h}^{d} C(k,h) c(n,d,k)   for d ≤ n,

and 0 for d > n. Here E(n,d) := n d − C(d+1,2) and c(n,d,k) is the
inversion coefficient of `inverseCoeff`. For an alphabet X of n letters
and a shift vector a, σ_X(a, I) is the elementary shift coefficient of
`MacdonaldFlowKernelSubset`.

## Main results

* `MacdonaldFlow.Kernel.positions_eq`: P_k(S) = M_{1,k}(S), the sum over
  all activity patterns with weight 1.
* `MacdonaldFlow.Kernel.marked_block`: for d ≤ n,
  M_{L_{n,d,·},d}(S) = z^(−E(n,d)) I_{n,d}(k ↦ P_k(S)).
* `MacdonaldFlow.Kernel.marked_shift`: for pairwise distinct nonzero
  letters u^(aⱼ) Xⱼ and every d, the block transform with the block
  weight, evaluated at the selected subset, is
  ∑_{|I| = d} σ_X(a, I) f(I).

## Sources

The block weight (1) and Theorem 1 are in the note
`bdd_kernel_flows.md`, §1, and the averaging argument that proves (1)
is the last paragraph of §2 of the same note, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The note embeds a block
of k positions in d positions by a uniformly chosen increasing
injection. A prescribed set of h active positions is then contained
with probability C(k,h)/C(d,h). The Lean outline is step 1 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {ι : Type*} [DecidableEq ι]

/-- The transform A_k(S) of k positions of one block that all have positive
throughput, on the remaining alphabet S. It is defined by
A_0(S) := f(S) and

    A_{k+1}(S) := (z^|S| − 1) A_k(S) + ∑_{i ∈ S} η ρ_S(i) A_k(S ∖ {i}).

Compared with `positions`, the term −1 removes the assignment with flow
zero on every edge at the position. That assignment has weight 1 and
leaves the alphabet unchanged (`rowValue_active`). -/
def active (x : ι → QQt) (f : Finset ι → QQt) : ℕ → Finset ι → QQt
  | 0, S => f S
  | k+1, S => (z ^ S.card - 1) * active x f k S +
      ∑ i ∈ S, eta * residue z x S i * active x f k (S.erase i)

/-- The sum ∑_{h=0}^{d} C(d,h) f(h), that is, the sum of f(|H|) over all
subsets H of a set of d positions. -/
def binomial (d : ℕ) (f : ℕ → QQt) : QQt :=
  ∑ h ∈ range (d+1), (d.choose h : QQt) * f h

/-- Splitting off the last position:
∑_{h=0}^{d+1} C(d+1,h) f(h) = ∑_{h=0}^{d} C(d,h) f(h) + ∑_{h=0}^{d} C(d,h) f(h+1).
The two sums on the right are the subsets without and with the last
position. -/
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

/-- The transform M_{w,d}(S) := ∑_{h=0}^{d} C(d,h) w(h) A_h(S) of a block of
d positions on the remaining alphabet S. Each position is idle or
active, and a pattern with h active positions contributes w(h) A_h(S).
Idle positions leave the alphabet unchanged and contribute 1. With w
the block weight L_{n,d,·} this is the block factor of formula (1) of
the source note (`marked_block`). -/
def marked (x : ι → QQt) (f : Finset ι → QQt) (w : ℕ → QQt) (d : ℕ) (S : Finset ι) : QQt :=
  binomial d fun h => w h * active x f h S

/-- Splitting off one position:

    M_{w,d+1}(S) = M_{w,d}(S) + (z^|S| − 1) M_{w',d}(S)
                     + ∑_{i ∈ S} η ρ_S(i) M_{w',d}(S ∖ {i}),

where w'(h) := w(h+1). If the position is idle the active count is
unchanged. If it is active the other positions use the shifted weight w'. -/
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

/-- P_k(S) = M_{1,k}(S), where 1 is the constant weight. Summing over all
activity patterns of k positions with weight 1 gives the transform of
`positions`. -/
theorem positions_eq (x : ι → QQt) (f : Finset ι → QQt) (k : ℕ) (S : Finset ι) :
    positions x f k S = marked x f (fun _ => 1) k S := by
  induction k generalizing S with
  | zero => simp [positions, marked, binomial, active]
  | succ k ih =>
    rw [positions, marked_succ]
    simp only [ih]
    ring

/-- For h ≤ d ≤ n,

    C(d,h) L_{n,d,h} = z^(−E(n,d)) ∑_{k=h}^{d} c(n,d,k) C(k,h),

where L_{n,d,h} is the block weight and E(n,d) := n d − C(d+1,2).
This is formula (1) multiplied by the number C(d,h) of placements of h
active positions. Each set of k retained positions contributes c(n,d,k)
once for each of the C(k,h) placements inside it. -/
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

/-- For d ≤ n, the block transform with the block weight is the scaled
inversion combination:
M_{L_{n,d,·},d}(S) = z^(−E(n,d)) I_{n,d}(k ↦ P_k(S)). -/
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

/-- Formula (1) of the source note for one block. Let the letters
yⱼ := u^(aⱼ) Xⱼ be pairwise distinct and nonzero and let d be a natural
number. Evaluate the terminal function at the complement of the
remaining alphabet, that is, at the set of selected letters. Then

    M_{L_{n,d,·},d}({0, …, n−1}) = ∑_{|I| = d} σ_X(a, I) f(I).

The block weight L_{n,d,·} inverts the binomial average over the
active positions, so the block of d positions acts as the elementary
shift of degree d. For d > n both the block weight and the sum over
d-element subsets are zero. `partialMap_complete` uses this result to
append a block to a word. -/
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
