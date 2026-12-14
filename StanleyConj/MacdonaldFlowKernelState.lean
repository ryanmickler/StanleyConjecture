import StanleyConj.MacdonaldFlowKernelTargets

/-!
# The target series in a state of the block elimination

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate positions of
the forward graph one at a time. This module describes the target
series in a state (a, S) of that elimination and shows that selecting a
letter moves the series from the state (a, S) to the state (a, S ∖ {i}).

## Notation

Work in ℚ(q,t) with z := t/q, u := t⁻¹ and Ω_z(v) := (1 − z v)/(1 − v).
Let x be the alphabet of n source letters. A state r = (a, S) consists
of the shift vector a after the completed blocks and the set S of
letters still available in the current block. Its updated shift
vector r⁺ := a + 1_{Sᶜ} (`updated`) advances the letters selected in
the current block. The shifted letters at a shift vector b are
u^(bⱼ) xⱼ (`nodes`), and u^b x denotes this alphabet. The series at a
sink after the shift vector a is

    𝔰_a := ∏ⱼ ∏_{p<s} (1 − u^p xⱼ T) · ∏ⱼ ∏_{p<aⱼ} Ω_z(u^p xⱼ T)   (`sink`).

The first factor is the product of the series of the direct edges.
Each selection of the letter j appends one boundary factor. Fix
τ ∈ ℕ (`limit`). In the state r, during the elimination of a block
whose positions lie before τ, the family 𝔗^τ_r of target series
(`series`) has the source product over S with the letters u^a x at
each position j < τ, the source product over all letters u^{r⁺} x at
each position j ≥ τ, and 𝔰_{r⁺} at each sink. Between blocks, at the
shift vector a, the family 𝔓_a of target series (`ready`) has the
source product over all letters u^a x at every position and 𝔰_a at
every sink.

The coefficient [T^d] P of a family of target series (`extract`) and
the family 𝔯_A P (`receive`) are those of `MacdonaldFlowKernelReceive`,
and 𝔢(y) (`emit`) is the coefficient of `MacdonaldFlowKernelVertex` at
the node value y. The edge series Q_e (`edgeSeries`), the set ℰ_{<k} of
edges leaving a source or one of the first k positions (`initial`) and
the set ℰ_j of outgoing edges of the position j (`row`) are those of
`MacdonaldFlowKernelEdges`.

## Main results

* `MacdonaldFlow.Kernel.emit_series`: substitute the node value
  u^(aᵢ) xᵢ of a selected letter i ∈ S into the outgoing series of a
  position of the current block and multiply them into the series of
  the state (a, S). If the demand d vanishes at the positions up to that
  position, the coefficient at d equals the coefficient at d of the
  series of the state (a, S ∖ {i}). This is the substitution (5) of the
  source note.
* `MacdonaldFlow.Kernel.ready_zero`: before any position is eliminated,
  the target series are 𝔯_{ℰ_{<0}} 1 = 𝔓_0.
* `MacdonaldFlow.Kernel.extract_ready`: at the end of a block,
  [T^d] 𝔗^τ_r = [T^d] 𝔓_{r⁺} for every demand vector d that vanishes at
  the positions j < τ.

## Sources

The substitution H[X + (u − 1)Y] and the factors (5) are in the
subsection “Composing the blocks” of §2 of the note
`bdd_kernel_flows.md`, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean outline is
step 2 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n R s : ℕ} {a : Fin n → ℕ} {S : Finset (Fin n)} {i : Fin n}

/-- The updated shift vector r⁺ := a + 1_{Sᶜ} of the state r = (a, S). The letters
selected in the current block form the complement of S, and each of
them is advanced by one. -/
def updated (r : RecordState n) := advance r.1 r.2ᶜ

/-- At the start of a block no letter is selected, so the state (a, all
letters) has updated shift vector (a, all letters)⁺ = a. -/
theorem updated_univ (a : Fin n → ℕ) : updated (a,univ) = a := by
  ext i
  simp [updated, advance]

/-- For i ∈ S, selecting i increments its coordinate: (a, S ∖ {i})⁺ is
(a, S)⁺ with the i-th coordinate replaced by aᵢ + 1. -/
theorem updated_erase (a : Fin n → ℕ) (_hi : i ∈ S) :
    updated (a,S.erase i) = Function.update (updated (a,S)) i (a i + 1) := by
  ext j
  by_cases h : j = i
  · subst j; simp [updated, advance]
  · simp [updated,advance,h]

/-- For i ∈ S, the shifted letter i at (a, S)⁺ equals u^(aᵢ) xᵢ, its
value at a, since i has not been selected in the current block. -/
theorem node_available (x : Fin n → QQt) (a : Fin n → ℕ) (hi : i ∈ S) :
    nodes x (updated (a,S)) i = nodes x a i := by
  simp [nodes, updated, advance, hi]

/-- For i ∈ S, the shifted letters at (a, S ∖ {i})⁺ are those at
(a, S)⁺ with the i-th letter replaced by u · u^(aᵢ) xᵢ. These are
the letters used at the positions of later blocks. -/
theorem nodes_erase (x : Fin n → QQt) (a : Fin n → ℕ) (hi : i ∈ S) :
    nodes x (updated (a,S.erase i)) = Function.update (nodes x (updated (a,S))) i (u * nodes x a i) := by
  rw [updated_erase a hi]
  ext j
  by_cases h : j = i
  · subst j; simp [nodes,pow_succ]; ring
  · simp [nodes,h]

/-- The series at a sink after the shift vector a,

    𝔰_a := ∏ⱼ ∏_{p<s} (1 − u^p xⱼ T) · ∏ⱼ ∏_{p<aⱼ} Ω_z(u^p xⱼ T).

The first factor is the product of the series of the direct edges. The
p-th selection of the letter j, at the shifted value u^p xⱼ, appends
the boundary factor Ω_z(u^p xⱼ T). -/
def sink (x : Fin n → QQt) (s : ℕ) (a : Fin n → ℕ) : PowerSeries QQt :=
  (∏ j, ∏ p : Fin s, binomSeries (u ^ p.val * x j)) *
    ∏ j, ∏ p ∈ range (a j), omegaSeries z (u ^ p * x j)

/-- For i ∈ S, the sink series satisfy
𝔰_{(a,S∖{i})⁺} = Ω_z(u^(aᵢ) xᵢ T) 𝔰_{(a,S)⁺}. -/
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

/-- The family 𝔗^τ_r of target series in the state r = (a, S) during the
elimination of a block whose positions lie before τ. At a position j < τ it is
the source product over S with the letters u^a x. Such a position is in
the current block or has already been eliminated with demand zero. At a
position j ≥ τ, in a later block, it is the source product over all
letters u^{r⁺} x. At a sink it is 𝔰_{r⁺}. -/
def series (x : Fin n → QQt) (s limit : ℕ) (r : RecordState n) :
    Target n R → PowerSeries QQt
  | .inl j => if j.val < limit then source z (nodes x r.1) r.2
      else source z (nodes x (updated r)) univ
  | .inr _ => sink x s (updated r)

/-- The family 𝔓_a of target series between blocks at the shift vector a:
the source product over all letters u^a x at every position, and 𝔰_a at
every sink. -/
def ready (x : Fin n → QQt) (s : ℕ) (a : Fin n → ℕ) : Target n R → PowerSeries QQt
  | .inl _ => source z (nodes x a) univ
  | .inr _ => sink x s a

/-- With all letters available, the series of the state (a, all letters)
are those between blocks: 𝔗^τ_{(a, all letters)} = 𝔓_a. -/
theorem series_univ (x : Fin n → QQt) (s limit : ℕ) (a : Fin n → ℕ) :
    series (R := R) x s limit (a,univ) = ready x s a := by
  funext j
  cases j <;> simp [series, ready, updated_univ]

/-- Every source product has constant term 1. -/
theorem source_zero (x : Fin n → QQt) (S : Finset (Fin n)) :
    coeff 0 (source z x S) = 1 := by
  rw [source, coeff_zero_eq_constantCoeff_apply, map_prod]
  exact prod_eq_one fun i _ => by rw [← coeff_zero_eq_constantCoeff_apply, omega_coeff]; simp

/-- The series at every intermediate position has constant term 1, also at
positions already eliminated. -/
theorem series_zero (x : Fin n → QQt) (s limit : ℕ) (r : RecordState n) (j : Fin R) :
    coeff 0 (series x s limit r (.inl j)) = 1 := by
  rw [series]
  split <;> exact source_zero _ _

/-- If the demand vector d vanishes at the positions j < τ, then
[T^d] 𝔗^τ_r = [T^d] 𝔓_{r⁺}. At the end of a
block this replaces the state by the shift vector after the block. -/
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

/-- Before any position is eliminated, the target series obtained from the
boundary edges out of the sources and from the direct edges are those
at the zero shift vector: 𝔯_{ℰ_{<0}} 1 = 𝔓_0 for the edge series Q_e. -/
theorem ready_zero (κ : YoungDiagram) (x : Fin n → QQt) (s : ℕ) :
    receive target (edgeSeries (s := s) (R := R) κ x) (initial 0) (fun _ => 1) = ready x s 0 := by
  have hn : nodes x 0 = x := by ext; simp [nodes]
  funext j
  cases j with
  | inl a => rw [initial_intermediate, ready, hn]
  | inr i => rw [initial_sink, ready]; simp [sink]

/-- Substitution of a selected letter. Let j be a position of the current
block, in the sense that a later position l lies in the same block as j
exactly when l < τ, and let the demand d vanish at the positions up
to j. For i ∈ S, substitute the node value u^(aᵢ) xᵢ in the series of
the outgoing edges ℰ_j of j and multiply them into the series 𝔗^τ_{(a,S)}
of the state (a, S). At the demand d this gives the same coefficient as
the series of the state (a, S ∖ {i}):

    𝔢(u^(aᵢ) xᵢ) = [T^d] 𝔗^τ_{(a,S∖{i})},

where 𝔢 is taken for the edges ℰ_j and the family 𝔗^τ_{(a,S)}. Within
the block the letter i is removed (`source_erase`). In later blocks it is replaced by u^(aᵢ+1) xᵢ
(`source_shift`). Each sink gains the factor Ω_z(u^(aᵢ) xᵢ T)
(`sink_erase`). This is the substitution (5) of the source note. -/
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
