import StanleyConj.GenKTTTranslationPairing
import StanleyConj.GenKTTCollisionPath

/-!
# The velocity of the vertical collision at parameter one

Section 2 of `notes/geometric_ktt/horn_separation.md`, equation (2) and the proof of the lemma after
(3). At a parameter t ≠ 0 the collision path consists of the first child `A` translated up by t and
the second child `B` at the origin (`JoinPoint.collision`). We differentiate the three graphs of
disjoint union at t = 1. This relates the velocity of the path to the unit upward translation of `A`
and the zero velocity of `B` (`JoinPoint.collisionVelocity`). `GenKTTPathHamiltonian` uses the
relation to show that the signed symplectic form pairs the velocity to zero with every union tangent
vector.
-/

noncomputable section

namespace UnionCorr.KTT

open Filter Topology MvPolynomial WGA StanleySmooth StanleySmooth.Horn Isospectral
open Window.AidealAux

variable {T A B : Triple} {z : T.V → ℂ}

/-- The vector whose `i`-th entry is the vertical weight of `i` times `z i`. If `z` is horizontally
fixed, this is the velocity of its collision path at parameter one (`hasDerivAt_collision_one`). -/
def Triple.collisionVelocity (T : Triple) (z : T.V → ℂ) (i : T.V) : ℂ :=
  (T.vertical i : ℂ) * z i

/-- The collision path of a horizontally fixed point `z` has derivative `T.collisionVelocity z` at
parameter one. The nonzero coordinates of `z` have positive vertical weight, so replacing negative
exponents by zero in the path does not affect the derivative. -/
theorem hasDerivAt_collision_one (hz : XFixedTriple z) :
    HasDerivAt (T.collision z) (T.collisionVelocity z) 1 := by
  apply hasDerivAt_pi.mpr
  intro i
  refine ((hasDerivAt_pow (T.vertical i).toNat (1 : ℂ)).mul_const (z i)).congr_deriv ?_
  by_cases hi : z i = 0
  · simp [Triple.collisionVelocity, hi]
  · have hw : ((T.vertical i).toNat : ℂ) = (T.vertical i : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (vertical_pos hz i hi).le
    simp [Triple.collisionVelocity, hw]

/-- The displaced point of `A` is the image of its monomial point under the substitution of y − 1
for y in each of the three ideals. This moves the support from the origin to the point (0,1). -/
theorem Triple.displaced_eq_move (A : Triple) :
    A.displaced = Move.triple ![0, -1] 0 := by
  have he : -(![0, 1] : Fin 2 → ℂ) = ![0, -1] := by funext i; fin_cases i <;> simp
  rw [Triple.displaced, he]

/-- Substituting y/a after y − 1 gives the same plane map as substituting
y − a after y/a. This is the sign convention for the moving centre. -/
private theorem scaleP_translate_one (a : ℂˣ) :
    (scaleP ![1, (a : ℂ)⁻¹]).toRingHom.comp
        (planeTranslation ![0, -1]).toRingEquiv.toRingHom =
      (planeTranslation ![0, -(a : ℂ)]).toRingEquiv.toRingHom.comp
        (scaleP ![1, (a : ℂ)⁻¹]).toRingHom := by
  have he : (scaleP ![1, (a : ℂ)⁻¹]).comp (planeTranslation ![0, -1]).toAlgHom =
      (planeTranslation ![0, -(a : ℂ)]).toAlgHom.comp (scaleP ![1, (a : ℂ)⁻¹]) := by
    have ht (t : ℂ) : (planeTranslation ![0, -t]).toAlgHom =
        aeval (R := ℂ) (fun j => X j + C (![0, -t] j)) := rfl
    rw [ht, ht]
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [scaleP, mul_add]
    rw [← map_mul, inv_mul_cancel₀ a.ne_zero, map_one]
  exact RingHom.ext fun f => DFunLike.congr_fun he f

/-- In the chart of one diagram, vertical scaling by a nonzero number `a` takes the monomial point
translated up by one unit to the monomial point translated up by `a`. -/
theorem torusAct_displaced_chart (ρ : YoungDiagram) (a : ℂˣ) :
    torusAct (chartWt ρ) (Pi.mulSingle .e2 a) (Move.move ![0, -1] 0) =
      Move.move ![0, -(a : ℂ)] 0 := by
  have hmap (x : ChartVar ρ → ℂ) :
      pointIdeal ρ (torusAct (chartWt ρ) (Pi.mulSingle .e2 a) x) =
        (pointIdeal ρ x).map (scaleP ![1, (a : ℂ)⁻¹]).toRingHom := by
    rw [LinCone.pointIdeal_torusAct]
    simp [LinCone.tT, dirWt, chiU_mulSingle]
    rfl
  have hzero : torusAct (chartWt ρ) (Pi.mulSingle .e2 a) 0 = 0 := by
    funext i
    simp [torusAct]
  have hp (t : ℂ) : (![0, -t] : Fin 2 → ℂ) 0 = 0 := rfl
  have hm := Move.isChartPoint_move (hp 1) (origin_isChartPoint ρ)
  have ha := Move.isChartPoint_move (hp a) (origin_isChartPoint ρ)
  refine (chart_of_monomialBasis ρ _ (chart_monomialBasis ρ _ ha).1).unique
    ⟨LinCone.isChartPoint_torusAct ρ _ hm, ?_⟩ ⟨ha, rfl⟩
  rw [hmap, Move.pointIdeal_move (hp 1) (origin_isChartPoint ρ), Ideal.map_map,
    scaleP_translate_one, ← Ideal.map_map, ← hmap, hzero,
    Move.pointIdeal_move (hp a) (origin_isChartPoint ρ)]

/-- For one diagram, vertical scaling by `a` takes a disjoint union with the two factors at
ordinates one and zero to the disjoint union with the factors at ordinates `a` and zero. -/
private theorem scale_centres_graph {ρ σ τ : YoungDiagram} {q : ChartVar τ → ℂ}
    (h : Etale.triple (Move.move ![0, -1] 0) 0 q ∈ unionSet ρ σ τ) (a : ℂˣ) :
    Etale.triple (Move.move ![0, -(a : ℂ)] 0) 0
      (torusAct (chartWt τ) (Pi.mulSingle .e2 a) q) ∈ unionSet ρ σ τ := by
  let p : TBasis → ℂˣ := Pi.mulSingle .e2 a
  have he (l : ChartVar ρ → ℂ) (r : ChartVar σ → ℂ) :
      torusAct (wT ρ σ τ) p (Etale.triple l r q) =
        Etale.triple (torusAct (chartWt ρ) p l) (torusAct (chartWt σ) p r)
          (torusAct (chartWt τ) p q) := Etale.triple_ext rfl rfl rfl
  have hzero : torusAct (chartWt σ) p 0 = 0 := by funext i; simp [torusAct]
  have hh := LinCone.unionSet_torusAct p h
  rw [he, hzero, torusAct_displaced_chart] at hh
  exact hh

/-- At a parameter `t ≠ 0` the collision path is a point with disjoint supports: the first child
is its monomial point translated up by `t`, and the second child is its monomial point at the
origin. -/
theorem JoinPoint.collision (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) {t : ℂ} (ht : t ≠ 0) :
    JoinPoint T A B (Move.triple ![0, -t] 0) 0 (T.collision z t) := by
  let a := Units.mk0 t ht
  have he : T.collision z t = torusAct T.w (Pi.mulSingle .e2 a) z := by
    rw [show T.collision z t = _ from collision_scale hz a]
    funext i
    simp only [Flow.scale, Triple.vertical, Triple.w, torusAct, chiU_mulSingle]
  rw [he]
  rw [Triple.displaced_eq_move] at J
  exact ⟨J.hm, J.hn, J.hl, scale_centres_graph J.mu a, scale_centres_graph J.nu a,
    scale_centres_graph J.lam a⟩

/-- Let `p` be a curve in affine space with complex derivative `v` at `s`, and suppose that `p t`
lies in the zero locus of `I` for all `t` near `s`. Then `v` is a Zariski tangent vector of `I` at
`p s`: the differential at `p s` of every element of `I` vanishes on `v`. -/
theorem mem_tanAt_of_hasDerivAt {ι : Type} [Fintype ι] {I : Ideal (MvPolynomial ι ℂ)}
    {p : ℂ → ι → ℂ} {v : ι → ℂ} {s : ℂ} (hp : HasDerivAt p v s)
    (h : ∀ᶠ t in 𝓝 s, p t ∈ zeroLocus ℂ I) : v ∈ tanAt I (p s) := by
  have hd (f : MvPolynomial ι ℂ) :
      HasDerivAt (fun t => eval (p t) f) (derivAt (p s) f v) s := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [eval_C, IdealMatch.derivAt_C]
      exact hasDerivAt_const _ _
    | add f g hf hg =>
      simp only [map_add, LinearMap.add_apply]
      exact hf.fun_add hg
    | mul_X f i hf =>
      simp only [map_mul, eval_X, derivAt_mul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, IdealMatch.derivAt_X]
      refine (hf.fun_mul (hasDerivAt_pi.mp hp i)).congr_deriv ?_
      ring
  apply mem_tanAt.mpr
  intro f hf
  have he : (fun t => eval (p t) f) =ᶠ[𝓝 s] fun _ => 0 :=
    h.mono fun t ht => ht f hf
  exact (hd f).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq he)

/-- If the horizontally fixed point `z` lies on the reduced union, then the velocity of its
collision path at parameter one is tangent to the union at `z`. -/
theorem collisionVelocity_mem_tanAt (hz : XFixedTriple z) (hu : T.onUnionAt z) :
    T.collisionVelocity z ∈ T.tangentAt z := by
  have h := mem_tanAt_of_hasDerivAt (I := unionIdeal T.1 T.2.1 T.2.2)
    (hasDerivAt_collision_one hz) (Eventually.of_forall (collision_mem hz hu))
  rw [collision_one] at h
  exact h

/-- For one of the three disjoint graphs, differentiating at parameter one
gives the vertical velocity of the displaced chart, zero on the fixed chart,
and the derivative of the corresponding parent chart. -/
private theorem collision_graph_velocity {ρ σ τ : YoungDiagram}
    {q : ℂ → ChartVar τ → ℂ} {v : ChartVar τ → ℂ} (hq : HasDerivAt q v 1)
    (h : ∀ t : ℂ, t ≠ 0 →
      Etale.triple (Move.move ![0, -t] 0) 0 (q t) ∈ unionSet ρ σ τ) :
    Etale.triple (verticalVelocity (Move.move ![0, -1] 0)) 0 v ∈
      tanAt (unionIdeal ρ σ τ) (Etale.triple (Move.move ![0, -1] 0) 0 (q 1)) := by
  let p (t : ℂ) : TVar ρ σ τ → ℂ := Etale.triple (Move.move ![0, -t] 0) 0 (q t)
  have hp : HasDerivAt p (Etale.triple (verticalVelocity (Move.move ![0, -1] 0)) 0 v) 1 := by
    apply hasDerivAt_pi.mpr
    rintro (i | i | i)
    · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical_at (origin_isChartPoint ρ) 1) i
    · exact hasDerivAt_const (1 : ℂ) (0 : ℂ)
    · exact hasDerivAt_pi.mp hq i
  apply mem_tanAt_of_hasDerivAt hp
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with t ht
  exact fun f hf => mem_vanishingIdeal_iff.mp hf _ (h t ht)

/-- At parameter one the following three velocities satisfy the relation `JoinVelocity`, that is,
they are tangent to the three graphs of disjoint union: the unit upward translation of the first
child at its displaced point, zero for the second child at the origin, and the velocity of the
collision path for the parent. The proof uses only the three graphs and the horizontal fixedness of
`z`. The children need not lie on their unions. -/
theorem JoinPoint.collisionVelocity (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) :
    JoinVelocity J (verticalVelocityT A.displaced) 0 (T.collisionVelocity z) := by
  have hd := hasDerivAt_pi.mp (hasDerivAt_collision_one hz)
  have h₁ := collision_graph_velocity (ρ := A.1) (σ := B.1) (τ := T.1)
    (q := fun t => comp1 (T.collision z t)) (v := comp1 (T.collisionVelocity z))
    (hasDerivAt_pi.mpr fun i => hd (.inl i)) (fun _ ht => (J.collision hz ht).mu)
  have h₂ := collision_graph_velocity (ρ := A.2.1) (σ := B.2.1) (τ := T.2.1)
    (q := fun t => comp2 (T.collision z t)) (v := comp2 (T.collisionVelocity z))
    (hasDerivAt_pi.mpr fun i => hd (.inr (.inl i))) (fun _ ht => (J.collision hz ht).nu)
  have h₃ := collision_graph_velocity (ρ := A.2.2) (σ := B.2.2) (τ := T.2.2)
    (q := fun t => comp3 (T.collision z t)) (v := comp3 (T.collisionVelocity z))
    (hasDerivAt_pi.mpr fun i => hd (.inr (.inr i))) (fun _ ht => (J.collision hz ht).lam)
  rw [collision_one] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · rw [Triple.displaced_eq_move]; exact h₁
  · rw [Triple.displaced_eq_move]; exact h₂
  · rw [Triple.displaced_eq_move]; exact h₃

/-- The relation of `JoinPoint.collisionVelocity`, with the parent velocity written as the
derivative of the collision path at parameter one. -/
theorem JoinPoint.deriv_collision_one (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) :
    JoinVelocity J (verticalVelocityT A.displaced) 0 (deriv (T.collision z) 1) := by
  rw [(hasDerivAt_collision_one hz).deriv]
  exact J.collisionVelocity hz

end UnionCorr.KTT
end
