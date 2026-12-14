import StanleyConj.MacdonaldFlowKernelEdges

/-!
# The outgoing factors of one intermediate position

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate positions of
the forward graph one at a time. This module computes, for one
position a and a node value y, the factor that the outgoing edges of a
contribute at each target after the substitution T ↦ yT. It also gives
the target series before any position is eliminated.

## Notation

Work in ℚ(q,t) with z := t/q, u := t⁻¹ and Ω_z(v) := (1 − z v)/(1 − v).
Use the forward graph, its edge series Q_e (`edgeSeries`) and its
targets, the set ℰ_a of outgoing edges of a position a (`row`) and the
set ℰ_{<k} of edges leaving a source or one of the first k positions
(`initial`), all of `MacdonaldFlowKernelEdges`. For a family P of
target series and a set A of edges, 𝔯_A P (`receive`) is the family of
`MacdonaldFlowKernelReceive` obtained by multiplying the series at each
target by the series of the edges of A ending there.

## Main results

* `MacdonaldFlow.Kernel.receive_sink`: the outgoing edge of a to sink i
  contributes the factor Ω_z(yT) to 𝔯_{ℰ_a} P.
* `MacdonaldFlow.Kernel.receive_intermediate`: the two outgoing edges of
  a to a later position b contribute Ω_{z⁻¹}(z y T), times Ω_z(u y T)
  when a and b lie in different blocks. These are the factors (5) of the
  source note.
* `MacdonaldFlow.Kernel.initial_intermediate` and
  `MacdonaldFlow.Kernel.initial_sink`: before any position is
  eliminated, the family 𝔯_{ℰ_{<0}} 1 has the source product
  ∏ⱼ Ω_z(xⱼ T) at every position and ∏ⱼ ∏_{p<s} (1 − u^p xⱼ T) at every
  sink.

## Sources

The factors are those of (5) in the subsection “Composing the blocks”
of §2 of the note `bdd_kernel_flows.md`, and the edge table is in §1 of
the same note, on the unpushed branch `codex/bdd-circular-lattice`
(commit `fd31fdf`). The graph is described in
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n R s : ℕ} {κ : YoungDiagram} {a b : Fin R}

/-- The substitution T ↦ yT sends Ω_z(xT) to Ω_z(xyT). -/
theorem omega_rescale (z x y : QQt) :
    rescale y (omegaSeries z x) = omegaSeries z (x*y) := by
  ext k
  rw [coeff_rescale, omega_coeff, omega_coeff, mul_pow]
  ring

/-- Exactly one outgoing edge of the position a ends at the sink i. -/
theorem sink_row (a : Fin R) (i : Fin n) :
    ((row a : Finset (Forward n R s)).filter fun e => target e = .inr i) = {(.inr (.inl (a,i)))} := by
  ext e
  simp only [row, mem_filter, mem_univ, true_and]
  rcases e with e | ⟨j,k⟩ | e | e <;> simp [origin,target]

/-- After the substitution T ↦ yT in the series of the outgoing edges of a,
the series at the sink i becomes Ω_z(yT) P_i. -/
theorem receive_sink (κ : YoungDiagram) (x : Fin n → QQt) (a : Fin R) (y : QQt)
    (P : Target n R → PowerSeries QQt) (i : Fin n) :
    receive target (fun e : Forward n R s => rescale y (edgeSeries κ x e)) (row a) P (.inr i) =
      omegaSeries z y * P (.inr i) := by
  rw [receive, sink_row, prod_singleton, edgeSeries, omega_rescale, one_mul]

/-- The internal edge from position a to a later position b with type label
k. The label false is type A and the label true is type B. -/
def link (h : a < b) (k : Bool) : Forward n R s :=
  .inr (.inr (.inl (⟨(a,b),h⟩,k)))

/-- For a < b, the outgoing edges of a that end at b are exactly the type A
edge and the type B edge from a to b. -/
theorem intermediate_row (h : a < b) :
    ((row a : Finset (Forward n R s)).filter fun e => target e = .inl b) =
      {link h false, link h true} := by
  ext e
  simp only [row, mem_filter, mem_univ, true_and]
  rcases e with e | e | ⟨⟨⟨i,j⟩,hij⟩,k⟩ | e
  · simp [origin,target,link]
  · simp [origin,target,link]
  · cases k <;> simp [origin,target,link, Subtype.mk.injEq]
  · simp [origin,target,link]

/-- For a < b, after the substitution T ↦ yT in the series of the outgoing
edges of a, the series at the position b becomes

    Ω_{z⁻¹}(z y T) · P_b               if a and b lie in the same block of κ,
    Ω_{z⁻¹}(z y T) Ω_z(u y T) · P_b    otherwise. -/
theorem receive_intermediate (κ : YoungDiagram) (x : Fin n → QQt) (h : a < b) (y : QQt)
    (P : Target n R → PowerSeries QQt) :
    receive target (fun e : Forward n R s => rescale y (edgeSeries κ x e)) (row a) P (.inl b) =
      omegaSeries z⁻¹ (z*y) * (if sameBlock κ a.val b.val then 1 else omegaSeries z (u*y)) *
        P (.inl b) := by
  have he : (link h false : Forward n R s) ∉ ({link h true} : Finset (Forward n R s)) := by
    simp [link]
  rw [receive, intermediate_row h, prod_insert he, prod_singleton]
  by_cases hh : sameBlock κ a.val b.val <;> simp [link,edgeSeries,omega_rescale,hh]

/-- Multiplying by the substituted series of the outgoing edges of a leaves
the constant coefficient of the series at every target unchanged. -/
theorem receive_constant (κ : YoungDiagram) (x : Fin n → QQt) (a : Fin R) (y : QQt)
    (P : Target n R → PowerSeries QQt) (j : Target n R) :
    coeff 0 (receive target (fun e : Forward n R s => rescale y (edgeSeries κ x e)) (row a) P j) =
      coeff 0 (P j) := by
  rw [receive, coeff_zero_eq_constantCoeff_apply, map_mul, map_prod]
  rw [prod_eq_one,one_mul, coeff_zero_eq_constantCoeff_apply]
  intro e _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, edgeSeries_zero, pow_zero, one_mul]

/-- Before any position is eliminated, the series at each position is the
source product ∏ⱼ Ω_z(xⱼ T) over the full alphabet. It is the product of
the series of the boundary edges from all sources. -/
theorem initial_intermediate (κ : YoungDiagram) (x : Fin n → QQt) (a : Fin R) :
    receive target (edgeSeries (s := s) κ x) (initial 0) (fun _ => 1) (.inl a) =
      source z x univ := by
  have he : ((initial 0 : Finset (Forward n R s)).filter fun e => target e = .inl a) =
      univ.image (fun j => Sum.inl (j,a)) := by
    ext e
    simp only [initial, mem_filter, mem_univ, true_and, mem_image]
    rcases e with ⟨j,b⟩ | e | ⟨p,k⟩ | e <;> simp [origin,target,eq_comm]
  rw [receive, he, prod_image, mul_one]
  · rfl
  · exact fun i _ j _ h => congrArg Prod.fst (Sum.inl.inj h)

/-- Before any position is eliminated, the series at the sink i is the
product ∏ⱼ ∏_{p<s} (1 − u^p xⱼ T) of the series of the direct edges
ending at i. -/
theorem initial_sink (κ : YoungDiagram) (x : Fin n → QQt) (i : Fin n) :
    receive target (edgeSeries (s := s) (R := R) κ x) (initial 0) (fun _ => 1) (.inr i) =
      ∏ j, ∏ a : Fin s, binomSeries (u ^ a.val * x j) := by
  have he : ((initial 0 : Finset (Forward n R s)).filter fun e => target e = .inr i) =
      univ.image (fun p : Fin n × Fin s => direct p.1 i p.2) := by
    ext e
    simp only [initial, mem_filter, mem_univ, true_and, mem_image]
    rcases e with ⟨j,b⟩ | ⟨b,k⟩ | ⟨p,k⟩ | ⟨j,k,a⟩ <;> simp [origin,target,direct,Prod.exists,eq_comm]
  rw [receive, he, prod_image, mul_one, Fintype.prod_prod_type]
  · rfl
  · rintro ⟨j,a⟩ _ ⟨k,b⟩ _ h
    simpa [direct] using h
end MacdonaldFlow.Kernel
