import StanleyConj.SmoothHornSeparation

/-!
# Separation preserving the tangent dimension

In *Geometric KTT (GKTT) and Hamiltonian separation*
(`notes/geometric_ktt/horn_separation.md`, 27 December 2026, §3), the local flow of a
Hamiltonian field moves a point of the union without changing the tangent dimension. This
module gives an algebraic version of that step on the affine chart.

Let a polynomial field preserve two ideals J and K, and let a test polynomial have nonzero
derivative along the field at a common zero p. Then `separate_of_stable_finrank_eq` gives a
common zero q where the test is nonzero and the tangent spaces of J at p and q have the same
dimension. The proof considers the scheme of common zeros together with a family of tangent
vectors for J. One determinant tests that the vectors are independent, and a second tests
that the differentials of selected equations of J are independent. The point q is found with
`Flow.Stable.exists_ne` from the smoothness proof. It is not claimed to be close to p.

The last two theorems apply this to the union when the relative horizontal translation of
the two inputs, `relativeX`, is not tangent to it at the monomial point.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow

namespace Incidence

variable {σ ι : Type}

/-- Coordinates of a base point and a family of ambient vectors indexed by `ι`. -/
abbrev Coordinates (σ ι : Type) := σ ⊕ (ι × σ)

/-- Use the vector with index `j` in both slots of the two-vector incidence equations.
The substitution fixes every base coordinate. -/
def diagonal (j : ι) : Flow.Slots σ → Coordinates σ ι
  | .inl i => .inl i
  | .inr (_, i) => .inr (j, i)

variable [Fintype σ]

/-- The polynomial field on the base and its differential on every vector. -/
def field (H : σ → Flow.Poly σ) : Coordinates σ ι → Flow.Poly (Coordinates σ ι)
  | .inl i => rename Sum.inl (H i)
  | .inr (j, i) => rename (diagonal j) (Flow.diff false (H i))

/-- Only the point must satisfy the additional equations in `K`. The vectors belong
to the full tangent space defined by `J`, including when the point is singular. -/
def constraints (ι : Type) (J K : Ideal (Flow.Poly σ)) : Set (Flow.Poly (Coordinates σ ι)) :=
  {g | (∃ f ∈ J, g = rename Sum.inl f) ∨ (∃ f ∈ K, g = rename Sum.inl f) ∨
    ∃ j, ∃ f ∈ J, g = rename (diagonal j) (Flow.diff false f)}

/-- The incidence scheme parametrizes a common zero and a family of tangent vectors
for the first ideal. The empty family still imposes both sets of base equations. -/
theorem incidence_iff (J K : Ideal (Flow.Poly σ)) (z : Coordinates σ ι → ℂ) :
    z ∈ zeroLocus ℂ (Ideal.span (constraints ι J K)) ↔
      z ∘ Sum.inl ∈ zeroLocus ℂ J ∧ z ∘ Sum.inl ∈ zeroLocus ℂ K ∧
      ∀ j, (fun i => z (.inr (j, i))) ∈ tanAt J (z ∘ Sum.inl) := by
  rw [zeroLocus_span]
  simp only [Set.mem_ofPred_eq, mem_zeroLocus_iff, aeval_eq_eval, mem_tanAt]
  constructor
  · intro h
    refine ⟨fun f hf => ?_, fun f hf => ?_, fun j f hf => ?_⟩
    · exact (eval_rename Sum.inl z f).symm.trans (h _ (Or.inl ⟨_, hf, rfl⟩))
    · exact (eval_rename Sum.inl z f).symm.trans (h _ (Or.inr (Or.inl ⟨_, hf, rfl⟩)))
    · have hd := h _ (Or.inr (Or.inr ⟨j, f, hf, rfl⟩))
      rw [eval_rename, Flow.eval_diff] at hd
      exact hd
  · rintro ⟨hJ, hK, ht⟩ _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨j, f, hf, rfl⟩)
    · rw [eval_rename, hJ f hf]
    · rw [eval_rename, hK f hf]
    · rw [eval_rename, Flow.eval_diff]
      exact ht j f hf

variable [Fintype ι]

/-- Projection to the base intertwines the lifted field with the original field. -/
theorem along_inl (H : σ → Flow.Poly σ) (f : Flow.Poly σ) :
    along (field (ι := ι) H) (rename Sum.inl f) = rename Sum.inl (along H f) := by
  rw [rename_eq_aeval]
  apply along_subst
  intro i
  rw [Function.comp_apply, along_X, ← rename_eq_aeval]
  rfl

/-- Each vector follows the same differential as the two slots in `Flow.lift`.
Thus the diagonal substitution commutes with differentiation. -/
theorem along_diagonal (H : σ → Flow.Poly σ) (j : ι) (f : Flow.Poly (Flow.Slots σ)) :
    along (field H) (rename (diagonal j) f) = rename (diagonal j) (along (Flow.lift H) f) := by
  rw [rename_eq_aeval]
  apply along_subst
  intro i
  rw [Function.comp_apply, along_X, ← rename_eq_aeval]
  rcases i with i | ⟨b, i⟩
  · rw [Flow.lift, Flow.base, rename_rename]
    rfl
  · simp only [diagonal, field, Flow.lift, Flow.diff, map_sum, map_mul, rename_X]

/-- The ideal of all incidence equations is stable before taking the radical, provided
the original field preserves both base ideals. -/
theorem stable_field (ι : Type) [Fintype ι] {J K : Ideal (Flow.Poly σ)} {H : σ → Flow.Poly σ}
    (hJ : Stable H J) (hK : Stable H K) :
    Stable (field H) (Ideal.span (constraints ι J K)) := by
  apply stable_span
  rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨j, f, hf, rfl⟩)
  · rw [along_inl]
    exact Ideal.subset_span (Or.inl ⟨_, hJ _ hf, rfl⟩)
  · rw [along_inl]
    exact Ideal.subset_span (Or.inr (Or.inl ⟨_, hK _ hf, rfl⟩))
  · rw [along_diagonal, Flow.along_diff]
    exact Ideal.subset_span (Or.inr (Or.inr ⟨j, _, hJ _ hf, rfl⟩))

/-- Suppose a family of vectors depending polynomially on a point is a basis of `T`
at `p`. Extend the dual basis by a linear retraction to `T` and evaluate its members
on the family. The determinant is one at `p`. Wherever it is nonzero, every subspace
containing the family has dimension at least that of `T`. -/
theorem exists_rank_test {α V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Submodule ℂ V} (b : Module.Basis ι ℂ T) (p : α → ℂ) (u : (α → ℂ) → ι → V)
    (hb : ∀ i, u p i = (b i : V))
    (hu : ∀ i (L : Module.Dual ℂ V), ∃ g : Flow.Poly α, ∀ q, eval q g = L (u q i)) :
    ∃ d : Flow.Poly α, eval p d = 1 ∧ ∀ q, eval q d ≠ 0 →
      ∀ U : Submodule ℂ V, (∀ i, u q i ∈ U) → Module.finrank ℂ T ≤ Module.finrank ℂ U := by
  classical
  obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  let L := b.equivFun.toLinearMap.comp π
  choose g hg using fun i j => hu i ((LinearMap.proj j).comp L)
  let A : Matrix ι ι (Flow.Poly α) := Matrix.of g
  have hA (q : α → ℂ) : eval q A.det = (Matrix.of fun i j => L (u q i) j).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hg i j q
  refine ⟨A.det, ?_, ?_⟩
  · have h1 : (Matrix.of fun i j => L (u p i) j) = 1 := by
      ext i j
      rw [Matrix.of_apply, hb, Matrix.one_apply]
      change b.equivFun (π (T.subtype (b i))) j = _
      rw [show π (T.subtype (b i)) = b i from LinearMap.congr_fun hπ _, b.equivFun_self]
    rw [hA, h1, Matrix.det_one]
  · intro q hq U hU
    rw [hA] at hq
    have hi : LinearIndependent ℂ (fun i => (⟨u q i, hU i⟩ : U)) :=
      LinearIndependent.of_comp (L.comp U.subtype) (Matrix.linearIndependent_rows_of_det_ne_zero hq)
    rw [Module.finrank_eq_card_basis b]
    exact hi.fintype_card_le_finrank

end Incidence

open Incidence

variable {σ : Type} [Fintype σ]

/-- Let a polynomial field preserve two ideals. At a common zero where a test polynomial
vanishes with nonzero derivative along the field, there is a common zero where the test
is nonzero and the tangent dimension for the first ideal is at least its original value.
The determinant for a basis of the original tangent space is imposed on the incidence
scheme together with the test. -/
theorem separate_of_stable {J K : Ideal (Flow.Poly σ)} {H : σ → Flow.Poly σ} {p : σ → ℂ}
    (hJ : Stable H J) (hK : Stable H K)
    (hp : p ∈ zeroLocus ℂ J) (hp' : p ∈ zeroLocus ℂ K)
    {f : Flow.Poly σ} (hf : eval p f = 0) (hd : eval p (along H f) ≠ 0) :
    ∃ q ∈ zeroLocus ℂ J, q ∈ zeroLocus ℂ K ∧ eval q f ≠ 0 ∧
      Module.finrank ℂ (tanAt J p) ≤ Module.finrank ℂ (tanAt J q) := by
  classical
  let ι := Fin (Module.finrank ℂ (tanAt J p))
  let b := Module.finBasis ℂ (tanAt J p)
  let z : Coordinates σ ι → ℂ := Sum.elim p (fun a => (b a.1 : σ → ℂ) a.2)
  let u : (Coordinates σ ι → ℂ) → ι → σ → ℂ := fun q j i => q (.inr (j, i))
  have hz : z ∈ zeroLocus ℂ (Ideal.span (constraints ι J K)) :=
    (Incidence.incidence_iff _ _ _).mpr ⟨hp, hp', fun i => (b i).property⟩
  have hu (j : ι) (L : Module.Dual ℂ (σ → ℂ)) :
      ∃ g : Flow.Poly (Coordinates σ ι), ∀ q, eval q g = L (u q j) := by
    refine ⟨rename (fun i => Sum.inr (j, i)) (linPoly 0 L), fun q => ?_⟩
    rw [eval_rename, eval_lin]
    rfl
  obtain ⟨d, hd1, hrank⟩ := exists_rank_test b z u (fun _ => rfl) hu
  have hn : eval z (along (field H) (rename Sum.inl f * d)) ≠ 0 := by
    rw [along_mul, along_inl, map_add, map_mul, map_mul, eval_rename, eval_rename, hd1]
    change eval p (along H f) * 1 + eval p f * _ ≠ 0
    rwa [hf, zero_mul, add_zero, mul_one]
  obtain ⟨y, hy, hne⟩ := (stable_field ι hJ hK).exists_ne hz hn
  obtain ⟨hq, hq', ht⟩ := (Incidence.incidence_iff J K y).mp hy
  rw [map_mul, eval_rename, mul_ne_zero_iff] at hne
  exact ⟨_, hq, hq', hne.1, hrank y hne.2 _ ht⟩

/-- The tangent dimension is bounded above by its value at `p` on a principal open
neighbourhood of `p`. Choose equations whose differentials form a basis of the image
of `J` at `p`, and apply the same determinant test to their differentials at `q`. -/
theorem exists_tanAt_finrank_le (J : Ideal (Flow.Poly σ)) (p : σ → ℂ) :
    ∃ d : Flow.Poly σ, eval p d = 1 ∧ ∀ q, eval q d ≠ 0 →
      Module.finrank ℂ (tanAt J q) ≤ Module.finrank ℂ (tanAt J p) := by
  let D := fun q => (J.restrictScalars ℂ).map (derivAt q)
  let b := Module.finBasis ℂ (D p)
  have hex (i : Fin (Module.finrank ℂ (D p))) :
      ∃ g ∈ J, derivAt p g = (b i : Module.Dual ℂ (σ → ℂ)) := (b i).property
  choose g hg hb using hex
  have hu (i : Fin (Module.finrank ℂ (D p))) (L : Module.Dual ℂ (Module.Dual ℂ (σ → ℂ))) :
      ∃ f : Flow.Poly σ, ∀ q, eval q f = L (derivAt q (g i)) := by
    let v := (Module.evalEquiv ℂ (σ → ℂ)).symm L
    refine ⟨along (C ∘ v) (g i), fun q => ?_⟩
    rw [eval_along, show eval q ∘ (C ∘ v) = v from funext fun _ => eval_C _]
    exact Module.apply_evalEquiv_symm_apply ℂ (σ → ℂ) _ L
  obtain ⟨d, hd, hrank⟩ := exists_rank_test b p (fun q i => derivAt q (g i)) hb hu
  refine ⟨d, hd, fun q hq => ?_⟩
  have h := hrank q hq (D q) (fun i => ⟨g i, hg i, rfl⟩)
  have hp := Subspace.finrank_add_finrank_dualCoannihilator_eq (D p)
  have hq' := Subspace.finrank_add_finrank_dualCoannihilator_eq (D q)
  change Module.finrank ℂ (D q).dualCoannihilator ≤ Module.finrank ℂ (D p).dualCoannihilator
  omega

/-- If a field preserves both ideals and the test has nonzero derivative at a common
zero, there is a common zero where the test is nonzero and the full tangent dimension
for the first ideal is unchanged. Multiplying the test by a determinant equal to one
at the starting point imposes the opposite dimension bound. -/
theorem separate_of_stable_finrank_eq {J K : Ideal (Flow.Poly σ)} {H : σ → Flow.Poly σ}
    {p : σ → ℂ} (hJ : Stable H J) (hK : Stable H K)
    (hp : p ∈ zeroLocus ℂ J) (hp' : p ∈ zeroLocus ℂ K)
    {f : Flow.Poly σ} (hd : eval p (along H f) ≠ 0) :
    ∃ q ∈ zeroLocus ℂ J, q ∈ zeroLocus ℂ K ∧ eval q f ≠ 0 ∧
      Module.finrank ℂ (tanAt J p) = Module.finrank ℂ (tanAt J q) := by
  by_cases hf : eval p f = 0
  · obtain ⟨d, hd1, hle⟩ := exists_tanAt_finrank_le J p
    have hn : eval p (along H (f * d)) ≠ 0 := by
      rwa [along_mul, map_add, map_mul, map_mul, hd1, hf, zero_mul, add_zero, mul_one]
    obtain ⟨q, hq, hq', hne, hge⟩ := separate_of_stable hJ hK hp hp'
      (by rw [map_mul, hf, zero_mul]) hn
    rw [map_mul, mul_ne_zero_iff] at hne
    exact ⟨q, hq, hq', hne.1, le_antisymm hge (hle q hne.2)⟩
  · exact ⟨p, hp, hp', hf, rfl⟩

/-- Suppose that the horizontal translation of the two inputs at speeds |ν| and -|μ|, with
fixed output, is not tangent to the union at a supported monomial triple. Then the union has a
horizontally fixed point with nonzero relative ordinate trace and the same tangent dimension
as the monomial triple. The tangent space is that of the union, not of its fixed locus. -/
theorem separated_of_obstruction_finrank_eq {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0) :
    ∃ p ∈ zeroLocus ℂ (unionIdeal μ ν lam),
      XFixedTriple p ∧ relativeTrace μ ν lam p ≠ 0 ∧
      Module.finrank ℂ (tanAt (unionIdeal μ ν lam) 0) =
        Module.finrank ℂ (tanAt (unionIdeal μ ν lam) p) := by
  obtain ⟨G, K, hg, hk, hp, hp', hd, hfix⟩ := Horn.separating_field hs hon hne
  obtain ⟨p, hu, hK, ht, hdim⟩ := separate_of_stable_finrank_eq hg hk hp hp' hd
  rw [eval_lin] at ht
  exact ⟨p, hu, hfix p hK, ht, hdim⟩

/-- The conclusion of `separated_of_obstruction_finrank_eq` with the equality of tangent
dimensions replaced by the inequality that bounds the dimension at the monomial triple. -/
theorem separated_of_obstruction {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0) :
    ∃ p ∈ zeroLocus ℂ (unionIdeal μ ν lam),
      XFixedTriple p ∧ relativeTrace μ ν lam p ≠ 0 ∧
      Module.finrank ℂ (tanAt (unionIdeal μ ν lam) 0) ≤
        Module.finrank ℂ (tanAt (unionIdeal μ ν lam) p) := by
  obtain ⟨p, hu, hfix, ht, hdim⟩ := separated_of_obstruction_finrank_eq hs hon hne
  exact ⟨p, hu, hfix, ht, hdim.le⟩

end UnionCorr.KTT
