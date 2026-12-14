import StanleyConj.MacdonaldFlowKernelEdges

/-!
# Outgoing factors at the current position

Compute the targets of a row of the graph in
`fd31fdf:notes/bdd_kernel_flows.md`, §§1–2. The type A and B edges
are separate at the level of assignments. Their series give the
quotient (5) exactly when they join distinct blocks.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n R s : ℕ} {κ : YoungDiagram} {a b : Fin R}

/-- Simultaneous substitution of the letter y multiplies the old
argument of Ω by y. -/
theorem omega_rescale (z x y : QQt) :
    rescale y (omegaSeries z x) = omegaSeries z (x*y) := by
  ext k
  rw [coeff_rescale, omega_coeff, omega_coeff, mul_pow]
  ring

/-- Exactly one edge goes from a given intermediate vertex to each sink. -/
theorem sink_row (a : Fin R) (i : Fin n) :
    ((row a : Finset (Forward n R s)).filter fun e => target e = .inr i) = {(.inr (.inl (a,i)))} := by
  ext e
  simp only [row, mem_filter, mem_univ, true_and]
  rcases e with e | ⟨j,k⟩ | e | e <;> simp [origin,target]

/-- The sink receives the ordinary boundary series at the chosen letter. -/
theorem receive_sink (κ : YoungDiagram) (x : Fin n → QQt) (a : Fin R) (y : QQt)
    (P : Target n R → PowerSeries QQt) (i : Fin n) :
    receive target (fun e : Forward n R s => rescale y (edgeSeries κ x e)) (row a) P (.inr i) =
      omegaSeries z y * P (.inr i) := by
  rw [receive, sink_row, prod_singleton, edgeSeries, omega_rescale, one_mul]

/-- The two edges of a strictly increasing pair of intermediate vertices. -/
def link (h : a < b) (k : Bool) : Forward n R s :=
  .inr (.inr (.inl (⟨(a,b),h⟩,k)))

/-- The forward labels between two increasing positions are exactly
their type A and type B edges. -/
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

/-- The extra Ω factor occurs exactly for an edge across two blocks. -/
theorem receive_intermediate (κ : YoungDiagram) (x : Fin n → QQt) (h : a < b) (y : QQt)
    (P : Target n R → PowerSeries QQt) :
    receive target (fun e : Forward n R s => rescale y (edgeSeries κ x e)) (row a) P (.inl b) =
      omegaSeries z⁻¹ (z*y) * (if sameBlock κ a.val b.val then 1 else omegaSeries z (u*y)) *
        P (.inl b) := by
  have he : (link h false : Forward n R s) ∉ ({link h true} : Finset (Forward n R s)) := by
    simp [link]
  rw [receive, intermediate_row h, prod_insert he, prod_singleton]
  by_cases hh : sameBlock κ a.val b.val <;> simp [link,edgeSeries,omega_rescale,hh]

/-- Applying a row never changes a constant coefficient at a target. -/
theorem receive_constant (κ : YoungDiagram) (x : Fin n → QQt) (a : Fin R) (y : QQt)
    (P : Target n R → PowerSeries QQt) (j : Target n R) :
    coeff 0 (receive target (fun e : Forward n R s => rescale y (edgeSeries κ x e)) (row a) P j) =
      coeff 0 (P j) := by
  rw [receive, coeff_zero_eq_constantCoeff_apply, map_mul, map_prod]
  rw [prod_eq_one,one_mul, coeff_zero_eq_constantCoeff_apply]
  intro e _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, edgeSeries_zero, pow_zero, one_mul]

/-- Every intermediate vertex starts with one source edge per letter. -/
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

/-- Before any position is processed the series at a sink is the
full product of direct clearing factors. -/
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
