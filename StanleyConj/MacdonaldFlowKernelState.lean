import StanleyConj.MacdonaldFlowKernelTargets

/-!
# The state of the target series within a block

Keep a shift vector a from earlier blocks and a subset S of the
letters still available in the current block. Later blocks already
see the letters chosen in this block shifted by u. A sink receives
one Ω factor for every such choice. See the product (5) in
`fd31fdf:notes/bdd_kernel_flows.md`, §2.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n R s : ℕ} {a : Fin n → ℕ} {S : Finset (Fin n)} {i : Fin n}

/-- The shift when the selected letters of the current block are
included. Its complement S is still available. -/
def updated (r : RecordState n) := advance r.1 r.2ᶜ

/-- At the start of a block no additional letter has been used. -/
theorem updated_univ (a : Fin n → ℕ) : updated (a,univ) = a := by
  ext i
  simp [updated, advance]

/-- Selecting an available letter increments just that coordinate. -/
theorem updated_erase (a : Fin n → ℕ) (_hi : i ∈ S) :
    updated (a,S.erase i) = Function.update (updated (a,S)) i (a i + 1) := by
  ext j
  by_cases h : j = i
  · subst j; simp [updated, advance]
  · simp [updated,advance,h]

/-- The node used during the current block is the same as its value
before the block, since each letter may be chosen at most once. -/
theorem node_available (x : Fin n → QQt) (a : Fin n → ℕ) (hi : i ∈ S) :
    nodes x (updated (a,S)) i = nodes x a i := by
  simp [nodes, updated, advance, hi]

/-- At later positions outside the current block the selected node
is replaced by u times its old value. -/
theorem nodes_erase (x : Fin n → QQt) (a : Fin n → ℕ) (hi : i ∈ S) :
    nodes x (updated (a,S.erase i)) = Function.update (nodes x (updated (a,S))) i (u * nodes x a i) := by
  rw [updated_erase a hi]
  ext j
  by_cases h : j = i
  · subst j; simp [nodes,pow_succ]; ring
  · simp [nodes,h]

/-- The shifted direct product of a single sink. A fresh factor Ω
records the choice of a source letter. -/
def sink (x : Fin n → QQt) (s : ℕ) (a : Fin n → ℕ) : PowerSeries QQt :=
  (∏ j, ∏ p : Fin s, binomSeries (u ^ p.val * x j)) *
    ∏ j, ∏ p ∈ range (a j), omegaSeries z (u ^ p * x j)

/-- One more letter at an available node multiplies the sink series
by its boundary factor. -/
theorem sink_erase (x : Fin n → QQt) (s : ℕ) (a : Fin n → ℕ) (hi : i ∈ S) :
    sink x s (updated (a,S.erase i)) = omegaSeries z (nodes x a i) * sink x s (updated (a,S)) := by
  rw [sink,sink,updated_erase a hi, mul_left_comm]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i)]
  conv_rhs => rhs; rw [← mul_prod_erase _ _ (mem_univ i)]
  have ht : updated (a,S) i = a i := by simp [updated, advance, hi]
  rw [Function.update_self, prod_range_succ, ht, ← mul_assoc, mul_comm _ (omegaSeries _ _)]
  unfold nodes
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Series at every target after processing part of a block.
The index limit is the first position after that block. -/
def series (x : Fin n → QQt) (s limit : ℕ) (r : RecordState n) :
    Target n R → PowerSeries QQt
  | .inl j => if j.val < limit then source z (nodes x r.1) r.2
      else source z (nodes x (updated r)) univ
  | .inr _ => sink x s (updated r)

/-- With no partial block, every remaining position uses the
entire shifted alphabet. -/
def ready (x : Fin n → QQt) (s : ℕ) (a : Fin n → ℕ) : Target n R → PowerSeries QQt
  | .inl _ => source z (nodes x a) univ
  | .inr _ => sink x s a

/-- All letters are available just before the current block. -/
theorem series_univ (x : Fin n → QQt) (s limit : ℕ) (a : Fin n → ℕ) :
    series (R := R) x s limit (a,univ) = ready x s a := by
  funext j
  cases j <;> simp [series, ready, updated_univ]

/-- All source products have constant term one. -/
theorem source_zero (x : Fin n → QQt) (S : Finset (Fin n)) :
    coeff 0 (source z x S) = 1 := by
  rw [source, coeff_zero_eq_constantCoeff_apply, map_prod]
  exact prod_eq_one fun i _ => by rw [← coeff_zero_eq_constantCoeff_apply, omega_coeff]; simp

/-- The target series in an intermediate position has constant term
one even if it has already been processed. -/
theorem series_zero (x : Fin n → QQt) (s limit : ℕ) (r : RecordState n) (j : Fin R) :
    coeff 0 (series x s limit r (.inl j)) = 1 := by
  rw [series]
  split <;> exact source_zero _ _

/-- At the end of the block all demands for its positions vanish.
The ready series at the updated shift therefore give the same value. -/
theorem extract_ready (x : Fin n → QQt) (s : ℕ) {limit : ℕ} (r : RecordState n)
    {d : Target n R → ℕ} (hd : PastZero limit d) :
    extract (series x s limit r) d = extract (ready x s (updated r)) d := by
  refine prod_congr rfl fun j _ => ?_
  cases j with
  | inr _ => rfl
  | inl j =>
    by_cases h : j.val < limit
    · rw [hd j h,series_zero,ready,source_zero]
    · rw [series,ite_eq_right h,ready]

/-- The initial target series are exactly the ones obtained from the
original sources and the binary direct edges of the graph. -/
theorem ready_zero (κ : YoungDiagram) (x : Fin n → QQt) (s : ℕ) :
    receive target (edgeSeries (s := s) (R := R) κ x) (initial 0) (fun _ => 1) = ready x s 0 := by
  have hn : nodes x 0 = x := by ext; simp [nodes]
  funext j
  cases j with
  | inl a => rw [initial_intermediate, ready, hn]
  | inr i => rw [initial_sink, ready]; simp [sink]

/-- Selecting i removes it from the remaining source factors in the
current block and shifts it at every later block. At a sink it appends
the corresponding Ω factor. This is the graph substitution in (5). -/
theorem emit_series (κ : YoungDiagram) (x : Fin n → QQt) (s limit : ℕ)
    (j : Fin R) (hj : ∀ l : Fin R, j < l → (sameBlock κ j.val l.val ↔ l.val < limit))
    {d : Target n R → ℕ} (hd : PastZero (j.val+1) d) (a : Fin n → ℕ) (hi : i ∈ S) :
    emit target (row j) (edgeSeries (s := s) κ x) (series x s limit (a,S)) d (nodes x a i) =
      extract (series x s limit (a,S.erase i)) d := by
  rw [emit,extract,extract]
  refine prod_congr rfl fun b _ => ?_
  cases b with
  | inr b =>
    rw [receive_sink, series, series, sink_erase _ _ _ hi]
  | inl b =>
    by_cases h : j < b
    · rw [receive_intermediate κ x h, series, series]
      by_cases hb : b.val < limit
      · rw [ite_eq_left ((hj b h).mpr hb), ite_eq_left hb, ite_eq_left hb,
          mul_one,mul_comm,source_erase z_ne _ hi]
      · rw [ite_eq_right (mt (hj b h).mp hb), ite_eq_right hb, ite_eq_right hb,
          nodes_erase _ _ hi, mul_comm, ← mul_assoc]
        have he := source_shift z_ne (nodes x (updated (a,S))) (mem_univ i) (u * nodes x a i)
        rw [node_available x a hi] at he
        rw [he]
    · have hv : b.val < j.val + 1 := Nat.lt_succ_of_le (Fin.le_def.mp (le_of_not_gt h))
      rw [hd b hv,receive_constant,series_zero,series_zero]
end MacdonaldFlow.Kernel
