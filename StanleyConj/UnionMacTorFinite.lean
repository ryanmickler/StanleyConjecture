import StanleyConj.UnionMacTorKoszul

/-! # Finiteness of Koszul Tor at the origin -/

open Module MvPolynomial UnionCorr.Isospectral
namespace UnionCorr.ConeTor
noncomputable section

variable {σ : Type} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ))
local notation "P" => MvPolynomial σ ℂ
local notation "B" => (P ⧸ I)

/-- The exterior coefficients embed each term into a finite product of copies of B
over the Noetherian polynomial ring. -/
instance finite_cochain (n : ℕ) : Module.Finite P (Cochain I n) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let f : Cochain I n →ₗ[P] (Set.powersetCard σ n → B) :=
    { toFun := coefficients I n
      map_add' := map_add _
      map_smul' := by
        intro r a
        funext s
        rw [coefficients_apply, Pi.smul_apply, coefficients_apply]
        rfl }
  exact Module.Finite.of_injective f (coefficients I n).injective

omit [Fintype σ] in
/-- The polynomial action is on the coefficient of a form. -/
theorem smul_form {n : ℕ} (r : P) (a : Cochain I n) :
    r • a = (LinearMap.mul ℂ B (Ideal.Quotient.mk I r)).compAlternatingMap a := by
  ext v
  rfl

/-- The P-module of cycles. Commutativity makes polynomial multiplication
compatible with the differential. -/
def polynomialCycles (n : ℕ) : Submodule P (Cochain I n) where
  carrier := cycles I n
  add_mem' := (cycles I n).add_mem
  zero_mem' := (cycles I n).zero_mem
  smul_mem' r a ha := by
    change d I n a = 0 at ha
    change d I n (r • a) = 0
    rw [smul_form, d, koszulCochainDifferential_comp_coeff]
    · rw [← d, ha]
      ext
      exact mul_zero (Ideal.Quotient.mk I r)
    · intro v
      ext x
      exact mul_left_comm (Ideal.Quotient.mk I r) (coord I v) x

omit [Fintype σ] in
/-- Insertion of a basis vector contracts multiplication by its variable.
Consequently every variable sends cycles to boundaries. -/
theorem variable_boundary {n : ℕ} (i : σ) (a : Cochain I n) (ha : a ∈ cycles I n) :
    (X i : P) • a ∈ boundaries I n := by
  let v := Finsupp.single i (1 : ℂ)
  have hv : coord I v = Ideal.Quotient.mk I (X i) := by simp [v, coord]
  rw [smul_form, ← hv]
  change koszulCochainDifferential (operators I) n a = 0 at ha
  cases n with
  | zero =>
    have h := koszul_insert_zero (operators I) v a
    rw [ha] at h
    exact (Submodule.mem_bot ..).mpr (h.symm.trans (by ext; rfl))
  | succ n =>
    refine ⟨a.curryLeft v, ?_⟩
    have h := koszul_insert_succ (operators I) v n a
    rw [ha, show (0 : Cochain I (n+2)).curryLeft v = 0 by ext; rfl, add_zero] at h
    exact h

/-- The class of a polynomial cycle modulo boundaries. -/
def project (n : ℕ) : polynomialCycles I n →+ Homology I n where
  toFun x := (projection I n) ⟨x.val, x.property⟩
  map_zero' := map_zero (projection I n)
  map_add' _ _ := map_add (projection I n) _ _

omit [Fintype σ] in
/-- A polynomial acts on homology through its value at the origin. -/
theorem project_smul {n : ℕ} (r : P) (x : polynomialCycles I n) :
    project I n (r • x) = constantCoeff r • project I n x := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [constantCoeff_C]
    change (projection I n) _ = c • (projection I n) _
    rw [← map_smul]
    apply congrArg
    apply Subtype.ext
    ext v
    exact IsScalarTower.algebraMap_smul P c (x.val v)
  | add r s hr hs => rw [map_add, add_smul, map_add, hr, hs, add_smul]
  | mul_X r i _ =>
    rw [map_mul, constantCoeff_X, mul_zero, zero_smul, mul_comm, mul_smul]
    apply (proj_zero (cycles I n) (cycleRelations I n) _).mpr
    exact variable_boundary I i (r • x).val (r • x).property

omit [Fintype σ] in
/-- A surjection that takes polynomial multiples to constant multiples sends
any finite polynomial generating set to a complex spanning set. -/
theorem finite_of_residue {M H : Type} [AddCommGroup M] [Module P M] [Module.Finite P M]
    [AddCommGroup H] [Module ℂ H] (f : M →+ H) (hf : Function.Surjective f)
    (hs : ∀ (r : P) (x : M), f (r • x) = constantCoeff r • f x) : Module.Finite ℂ H := by
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := P) (M := M)
  let W := Submodule.span ℂ (Set.range (f ∘ v))
  have hW : W = ⊤ := by
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨z, rfl⟩ := hf y
    have hz : z ∈ Submodule.span P (Set.range v) := by rw [hv]; trivial
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul r x _ hx => rw [hs]; exact W.smul_mem _ hx
  exact ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range _, hW⟩⟩

/-- Every Koszul homology group is finite-dimensional. A finite generating
set of polynomial cycles spans modulo boundaries over the residue field. -/
instance finite_homology (n : ℕ) : Module.Finite ℂ (Homology I n) := by
  let u : polynomialCycles I n → cycles I n := fun x => ⟨x.val, x.property⟩
  have hu : Function.Surjective u := fun x => ⟨⟨x.val, x.property⟩, rfl⟩
  have h : Function.Surjective (projection I n) := proj_surj _ _
  have hs : Function.Surjective (project I n) := h.comp hu
  have hp : Module.Finite P (polynomialCycles I n) := inferInstance
  exact finite_of_residue (σ := σ) (project I n) hs (project_smul I)

end
end UnionCorr.ConeTor
