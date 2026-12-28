import StanleyConj.GenKTTJoinPoint

/-!
# Linearity of the disjoint tangent lift

At a disjoint point `z` of a parent `T`, velocities of the two children and of the parent are
related when they are tangent to the three disjoint graphs (`JoinVelocity`). This relation is
linear, and the child velocities determine the parent velocity. `JoinPoint.linearLift` therefore
turns the existence of lifts into a linear map of tangent spaces. `GenKTTDisjointLift.lean`
proves that the map is injective and deduces (3) in §2 of
`notes/geometric_ktt/horn_separation.md`.
-/

noncomputable section
namespace UnionCorr.KTT
open WGA StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}

/-- Velocities `v` at `x`, `w` at `y` and `u` at `z` are related if in each of the three diagrams
their components form a tangent vector to the reduced union correspondence with the two children
as inputs and the parent as output. Here `v`, `w` and `u` are arbitrary vectors in the chart
coordinates. They are not required to be tangent to the union correspondences of `A`, `B` and
`T`. -/
structure JoinVelocity (J : JoinPoint T A B x y z)
    (v : A.V → ℂ) (w : B.V → ℂ) (u : T.V → ℂ) : Prop where
  /-- Tangency in the first input diagram. -/
  mu : Etale.triple (comp1 v) (comp1 w) (comp1 u) ∈
    tanAt (unionIdeal A.1 B.1 T.1) (Etale.triple (comp1 x) (comp1 y) (comp1 z))
  /-- Tangency in the second input diagram. -/
  nu : Etale.triple (comp2 v) (comp2 w) (comp2 u) ∈
    tanAt (unionIdeal A.2.1 B.2.1 T.2.1) (Etale.triple (comp2 x) (comp2 y) (comp2 z))
  /-- Tangency in the output diagram. -/
  lam : Etale.triple (comp3 v) (comp3 w) (comp3 u) ∈
    tanAt (unionIdeal A.2.2 B.2.2 T.2.2) (Etale.triple (comp3 x) (comp3 y) (comp3 z))

namespace JoinVelocity

variable {J : JoinPoint T A B x y z}
variable {v v' : A.V → ℂ} {w w' : B.V → ℂ} {u u' : T.V → ℂ}

/-- Forming the chart triple commutes with adding velocities. -/
private theorem triple_add {ρ σ τ : YoungDiagram}
    (l l' : ChartVar ρ → ℂ) (r r' : ChartVar σ → ℂ) (q q' : ChartVar τ → ℂ) :
    Etale.triple (l+l') (r+r') (q+q') = Etale.triple l r q + Etale.triple l' r' q' :=
  Etale.triple_ext rfl rfl rfl

/-- Forming the chart triple commutes with scaling velocities. -/
private theorem triple_smul {ρ σ τ : YoungDiagram}
    (a : ℂ) (l : ChartVar ρ → ℂ) (r : ChartVar σ → ℂ) (q : ChartVar τ → ℂ) :
    Etale.triple (a • l) (a • r) (a • q) = a • Etale.triple l r q :=
  Etale.triple_ext rfl rfl rfl

/-- Sums of related velocities are related. -/
theorem add (h : JoinVelocity J v w u) (h' : JoinVelocity J v' w' u') :
    JoinVelocity J (v+v') (w+w') (u+u') := by
  refine ⟨?_, ?_, ?_⟩
  · exact (triple_add (comp1 v) (comp1 v') (comp1 w) (comp1 w') (comp1 u) (comp1 u')).symm ▸
      Submodule.add_mem _ h.mu h'.mu
  · exact (triple_add (comp2 v) (comp2 v') (comp2 w) (comp2 w') (comp2 u) (comp2 u')).symm ▸
      Submodule.add_mem _ h.nu h'.nu
  · exact (triple_add (comp3 v) (comp3 v') (comp3 w) (comp3 w') (comp3 u) (comp3 u')).symm ▸
      Submodule.add_mem _ h.lam h'.lam

/-- Scalar multiples of related velocities are related. -/
theorem smul (h : JoinVelocity J v w u) (a : ℂ) : JoinVelocity J (a • v) (a • w) (a • u) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (triple_smul a (comp1 v) (comp1 w) (comp1 u)).symm ▸ Submodule.smul_mem _ a h.mu
  · exact (triple_smul a (comp2 v) (comp2 w) (comp2 u)).symm ▸ Submodule.smul_mem _ a h.nu
  · exact (triple_smul a (comp3 v) (comp3 w) (comp3 u)).symm ▸ Submodule.smul_mem _ a h.lam

/-- If both child velocities are zero, a related parent velocity is zero. -/
theorem output_zero (h : JoinVelocity J 0 0 u) : u = 0 := by
  apply Etale.triple_ext
  · exact Etale.comp3_eq_zero_of_mem_unionSet J.hm J.mu h.mu rfl rfl
  · exact Etale.comp3_eq_zero_of_mem_unionSet J.hn J.nu h.nu rfl rfl
  · exact Etale.comp3_eq_zero_of_mem_unionSet J.hl J.lam h.lam rfl rfl

/-- The parent velocity is unique for a fixed pair of child velocities. -/
theorem unique (h : JoinVelocity J v w u) (h' : JoinVelocity J v w u') : u = u' := by
  have hd := h.add (h'.smul (-1))
  simp only [neg_one_smul, add_neg_cancel] at hd
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hd.output_zero)

end JoinVelocity

/-- Suppose that every pair of tangent vectors at `x` and `y` has a related tangent vector at
`z`. Then there is a linear map from the product of the two child tangent spaces to the parent
tangent space whose value on each pair is related to it. The related parent vector is unique, so
the map does not depend on a choice. -/
theorem JoinPoint.linearLift (J : JoinPoint T A B x y z)
    (lift : ∀ v : A.tangentAt x, ∀ w : B.tangentAt y,
      ∃ u : T.tangentAt z, JoinVelocity J v.val w.val u.val) :
    ∃ f : (A.tangentAt x × B.tangentAt y) →ₗ[ℂ] T.tangentAt z,
      ∀ p, JoinVelocity J p.1.val p.2.val (f p).val := by
  choose f hf using lift
  refine ⟨{ toFun := fun p => f p.1 p.2
            map_add' := fun p q => Subtype.ext ((hf _ _).unique ((hf p.1 p.2).add (hf q.1 q.2)))
            map_smul' := fun a p => Subtype.ext ((hf _ _).unique ((hf p.1 p.2).smul a)) },
          fun p => hf p.1 p.2⟩

end UnionCorr.KTT
