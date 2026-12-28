import StanleyConj.SmoothHornField

/-!
# A polynomial field agreeing with prescribed Hamiltonian velocities

In *Geometric KTT (GKTT) and Hamiltonian separation*
(`notes/geometric_ktt/horn_separation.md`, §2,
proof of the lemma after (3)), the differential of a union equation prescribes
the velocity along the collision curve. We use the constrained system from
`StanleySmooth.Horn.Field.exists_field` for a specified equation. Its determinant
squared clears the denominator and makes the field vanish on the singular locus
of the system. The pairing convention here tests the velocity on the right.
-/

namespace UnionCorr.KTT

open Matrix Module MvPolynomial WGA StanleySmooth.Horn.Field

variable {σ : Type}

/-- If a specialized linear system has a solution u, the polynomial adjugate
construction evaluates to the determinant squared times u. The identity
`adjugate_mul` applies even at points where the determinant vanishes. -/
private theorem eval_solve_of_solution {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α (MvPolynomial σ ℂ)) (b : α → MvPolynomial σ ℂ) (p : σ → ℂ)
    (u : α → ℂ) (hu : M.map (eval p) *ᵥ u = eval p ∘ b) :
    eval p ∘ solve M b = eval p (M.det ^ 2) • u := by
  have hadj : M.adjugate.map (eval p) = (M.map (eval p)).adjugate := by
    simpa only [RingHom.mapMatrix_apply] using (eval p).map_adjugate M
  funext i
  simp only [Function.comp_apply, solve, Pi.smul_apply, smul_eq_mul, map_mul,
    RingHom.map_mulVec, hadj, ← hu, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    RingHom.map_det, RingHom.mapMatrix_apply, pow_two, mul_assoc]

variable [Fintype σ]

/-- A chart tangent solving the ambient pairing equation solves the augmented
system with zero auxiliary coordinates. The chart tangent condition supplies
the lower block, and testing against all ambient vectors supplies the upper block. -/
private theorem augmented_rhs_of_pairing {ι : Type} [Fintype ι]
    (Ω : Matrix σ σ ℂ) {J : Ideal (MvPolynomial σ ℂ)} (g : ι → MvPolynomial σ ℂ)
    (hg : ∀ i, g i ∈ J) (f : MvPolynomial σ ℂ) (p v : σ → ℂ) (hv : v ∈ tanAt J p)
    (hpair : ∀ y, y ⬝ᵥ Ω *ᵥ v = derivAt p f y) :
    (system Ω g).map (eval p) *ᵥ Sum.elim v 0 = eval p ∘ rhs ι f := by
  classical
  rw [eval_system]
  have hker : jac g p *ᵥ v = 0 :=
    (jac_ker g p v).mpr fun i => mem_tanAt.mp hv _ (hg i)
  have he (x : σ ⊕ ι → ℂ) :
      x ⬝ᵥ augment Ω (jac g p) *ᵥ Sum.elim v 0 = x ⬝ᵥ (eval p ∘ rhs ι f) := by
    rw [augment_pair, rhs_pair, Sum.elim_comp_inl, Sum.elim_comp_inr, hker,
      dotProduct_zero, dotProduct_zero, add_zero, add_zero, hpair]
  funext i
  simpa only [single_dotProduct, one_mul] using he (Pi.single i 1)

/-- Let J be the chart ideal and I the union ideal. Assume Ω is nondegenerate
on V, which contains the chart tangent at zero, and the union tangents on S
are isotropic with dimension at least half that of V. Each equation f of I
gives a polynomial field tangent to I on S and a polynomial d nonzero at zero.
At every point where a chart tangent v satisfies the pairing equation against
all ambient vectors, the field equals d times v. This agreement holds off S
as well, and both sides vanish where the augmented matrix is singular. -/
theorem exists_field_solve (Ω : Matrix σ σ ℂ) (J I : Ideal (MvPolynomial σ ℂ))
    (V : Submodule ℂ (σ → ℂ)) (S : Set (σ → ℂ)) (f : MvPolynomial σ ℂ)
    (hnd : ∀ y ∈ V, (∀ x ∈ V, x ⬝ᵥ Ω *ᵥ y = 0) → y = 0)
    (hJI : J ≤ I) (hV : tanAt J 0 ≤ V)
    (hdim : ∀ p ∈ S, finrank ℂ V ≤ 2 * finrank ℂ (tanAt I p))
    (hiso : ∀ p ∈ S, ∀ x ∈ tanAt I p, ∀ y ∈ tanAt I p, x ⬝ᵥ Ω *ᵥ y = 0)
    (hf : f ∈ I) :
    ∃ (H : σ → MvPolynomial σ ℂ) (d : MvPolynomial σ ℂ),
      (∀ p ∈ S, eval p ∘ H ∈ tanAt I p) ∧ eval 0 d ≠ 0 ∧
      ∀ p v, v ∈ tanAt J p → (∀ y, y ⬝ᵥ Ω *ᵥ v = derivAt p f y) →
        eval p ∘ H = eval p d • v := by
  classical
  obtain ⟨r, g, hg, hr, hlin, hker⟩ := constraints J V hV
  have hVker (x) : x ∈ V ↔ jac g 0 *ᵥ x = 0 := (hker x).trans (jac_ker g 0 x).symm
  have hdet : (augment Ω (jac g 0)).det ≠ 0 := by
    apply det_augment_ne _ _ _ (jac_independent hlin)
    exact fun y hy h => hnd y ((hVker y).mpr hy) fun x hx => h x ((hVker x).mp hx)
  let M := system Ω g
  let b := rhs (Fin r) f
  let z := solve M b
  have hM (p : σ → ℂ) : M.map (eval p) = augment Ω (jac g p) := eval_system Ω g p
  refine ⟨z ∘ Sum.inl, M.det ^ 2, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h : (M.map (eval p)).det = 0
    · have hz : eval p ∘ z = 0 := eval_solve_zero M b p h
      rw [← Function.comp_assoc, hz, Pi.zero_comp]
      exact Submodule.zero_mem _
    have he := eval_solve M b p
    rw [hM] at h he
    apply augmented_mem (tanAt I p) h (z := eval p ∘ z)
    · rw [Fintype.card_fin]
      have := hdim p hp
      omega
    · exact fun x hx => (jac_ker g p x).mpr fun i => mem_tanAt.mp hx _ (hJI (hg i))
    · exact hiso p hp
    · intro x hx
      rw [he, dotProduct_smul, rhs_pair, mem_tanAt.mp hx f hf, smul_zero]
  · rw [map_pow, RingHom.map_det, RingHom.mapMatrix_apply, hM]
    exact pow_ne_zero 2 hdet
  · intro p v hv hpair
    have hz : eval p ∘ z = eval p (M.det ^ 2) • Sum.elim v 0 :=
      eval_solve_of_solution M b p _ (augmented_rhs_of_pairing Ω g hg f p v hv hpair)
    rw [← Function.comp_assoc, hz, Pi.smul_comp, Sum.elim_comp_inl]

end UnionCorr.KTT
