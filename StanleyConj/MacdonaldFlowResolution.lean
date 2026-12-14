import StanleyConj.UnionKPolyFree

/-!
# Graded free resolutions and the K-polynomial

This module defines finite graded free resolutions of a quotient of a polynomial
ring and proves that the K-polynomial of the quotient is the alternating sum of
the shifts of the free generators. It is general commutative algebra. It is
used to state the flow resolution conjecture
(`MacdonaldFlow.Cone.FlowResolutionConjecture`), which asks
for a resolution of the coordinate ring of the tangent cone of the union
correspondence whose generators are labelled by flows.

## Notation

* A weight (`MacdonaldFlow.Weight`) is an element of ℤ³ with basis e1, e2 and deg:
  the exponents of the two characters q and u = t⁻¹ of the plane torus and the
  ordinary polynomial degree.
* The polynomial ring is ℂ[z_σ] with a grading w by weights, and I is an ideal.
  The Hilbert function `Geo.hilb w I γ` is the dimension of the weight γ part of
  ℂ[z_σ]/I, and the K-polynomial `Geo.kPoly w I` is the Hilbert series of ℂ[z_σ]/I
  multiplied by ∏_σ (1 − e^{w(σ)}), as a function of weights. `UnionCorr.kEval q u`
  evaluates it at the two characters and forgets ordinary degree.
* Free terms F (`MacdonaldFlow.FreeTerms`) consist of ranks r_i of free modules in
  homological degrees 0 ≤ i < b and a weight shift for each generator.

## Main results

* `MacdonaldFlow.FreeTerms.Resolution` is a finite graded free resolution of
  ℂ[z_σ]/I with the ranks and shifts F. It consists of linear maps on each weight
  piece that are exact in every weight and are induced by maps of modules over
  the polynomial ring.
* `MacdonaldFlow.FreeTerms.Resolution.hilb_eq_sum`,
  `MacdonaldFlow.FreeTerms.Resolution.kPoly_eq_sum` and
  `MacdonaldFlow.FreeTerms.Resolution.kEval_eq_sum`: for a positive grading, the
  Hilbert function is the alternating sum of the Hilbert functions of the free
  terms, the coefficient of e^γ in the K-polynomial is the sum of (−1)^i over the
  generators in homological degree i with shift γ, and the evaluated
  K-polynomial is the sum over generators of (−1)^i q^a u^b, where (a, b) are the
  plane exponents of the shift.

## Sources

`notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`, §§1 and
3–6, constructs a complex with generators indexed by flows for the flow polytope
with one intermediate vertex. For the three corners ((2,1),(2,1);(3,2,1)), §6
lifts it to a free resolution of the coordinate ring of the tangent cone. These
are written proofs with an exact computation. §9 of the same note states the
flow resolution conjecture for triples with nonempty inputs and Schur
support. See `notes/inprogress/macdonald_flow_polytope/stabilization.md`,
§§3–5, for the written argument by adding identity pairs, that is,
direct summands A(−a) → A(−a) with identity differential, and
`MacdonaldFlowDiagramCriterion` for the two hypotheses still needed in Lean.
-/

noncomputable section

open MvPolynomial Geo UnionCorr Finset

namespace MacdonaldFlow

/-- A weight: an element of ℤ³ with basis e1, e2 and deg, recording the exponents
of the plane characters q and u = t⁻¹ and the ordinary polynomial degree. -/
abbrev Weight := TBasis →₀ ℤ

/-- The ranks and shifts of a finite sequence of graded free modules: a bound b, a
rank r_i for each homological degree i ≥ 0 with r_i = 0 for i ≥ b, and a weight
shift for each of the r_i generators in degree i. -/
structure FreeTerms where
  bound : ℕ
  rank : ℕ → ℕ
  bounded : ∀ i, bound ≤ i → rank i = 0
  shift : ∀ i, Fin (rank i) → Weight

namespace FreeTerms

/-- A generator: a homological degree i and an index j < r_i. -/
abbrev Generator (F : FreeTerms) := Σ i, Fin (F.rank i)

/-- The finite set of all generators, in homological degrees i < b. -/
def generators (F : FreeTerms) : Finset F.Generator :=
  (range F.bound).sigma fun _ => univ

/-- The term (−1)^i q^a u^b of a generator in homological degree i whose shift has
plane exponents (a, b). The ordinary degree of the shift is ignored. -/
def signedMonomial {K : Type*} [Field K] (F : FreeTerms) (q u : K) (g : F.Generator) : K :=
  (-1) ^ g.1 * q ^ F.shift g.1 g.2 .e1 * u ^ F.shift g.1 g.2 .e2

variable {σ : Type} (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ))

/-- The weight γ part of the free module in homological degree i: tuples of
polynomials whose j-th entry has weight γ minus the shift of generator j. -/
abbrev piece (F : FreeTerms) (i : ℕ) (γ : Weight) :=
  ∀ j : Fin (F.rank i), ↥(gradedPiece w (γ - F.shift i j))

/-- The weight γ part of ℂ[z_σ]/I, as in the definition of `Geo.hilb`. -/
abbrev quotientPiece (γ : Weight) :=
  ↥(gradedPiece w γ) ⧸ (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype

/-- The underlying tuple of polynomials of an element of a weight piece. -/
def coordinates {F : FreeTerms} {i : ℕ} {γ : Weight} (x : F.piece w i γ) :
    Fin (F.rank i) → MvPolynomial σ ℂ := fun j => x j

/-- A finite graded free resolution of ℂ[z_σ]/I with the ranks and shifts F. It
consists of an augmentation from the free module in degree 0 to ℂ[z_σ]/I and
differentials from degree i + 1 to degree i, given as linear maps on each weight
piece. The sequence is exact at every weight, including ordinary degree. The
last two fields require that the augmentation and each differential are
induced by a single map of modules over ℂ[z_σ], so the weight pieces form a
complex of graded free modules. -/
structure Resolution (F : FreeTerms) where
  /-- The augmentation in weight γ, from the free module in degree 0 to the weight
  γ part of ℂ[z_σ]/I. -/
  aug : ∀ γ, F.piece w 0 γ →ₗ[ℂ] quotientPiece w I γ
  /-- The differential in weight γ from the free module in degree i + 1 to the
  free module in degree i. -/
  d : ∀ i γ, F.piece w (i+1) γ →ₗ[ℂ] F.piece w i γ
  /-- The augmentation is surjective in every weight. -/
  onto : ∀ γ, Function.Surjective (aug γ)
  /-- In every weight, the image of the first differential is the kernel of the
  augmentation. -/
  exact_zero : ∀ γ, LinearMap.range (d 0 γ) = LinearMap.ker (aug γ)
  /-- In every weight and every degree i, the image of the differential from
  degree i + 2 is the kernel of the differential from degree i + 1. -/
  exact_succ : ∀ i γ, LinearMap.range (d (i+1) γ) = LinearMap.ker (d i γ)
  /-- A single ℂ[z_σ]-linear map induces the augmentation in every weight: for
  every element x and every homogeneous polynomial f of the same weight, the
  augmentation of x is the class of f if and only if the linear map sends the
  tuple of x to the class of f. -/
  aug_linear : ∃ a : (Fin (F.rank 0) → MvPolynomial σ ℂ) →ₗ[MvPolynomial σ ℂ]
      (MvPolynomial σ ℂ ⧸ I), ∀ γ (x : F.piece w 0 γ) (f : gradedPiece w γ),
      aug γ x = Submodule.Quotient.mk f ↔
        a (coordinates w x) = Ideal.Quotient.mk I f.val
  /-- For each i, a single ℂ[z_σ]-linear map induces the differential in every
  weight on the underlying tuples of polynomials. -/
  d_linear : ∀ i, ∃ δ : (Fin (F.rank (i+1)) → MvPolynomial σ ℂ) →ₗ[MvPolynomial σ ℂ]
      (Fin (F.rank i) → MvPolynomial σ ℂ), ∀ γ (x : F.piece w (i+1) γ),
      coordinates w (d i γ x) = δ (coordinates w x)

variable [Fintype σ] {w I} {F : FreeTerms}

/-- For the zero ideal, the Hilbert function is the dimension of the weight piece
of the polynomial ring. -/
private theorem hilb_zero (w : σ → Weight) (hw : IsPositiveGrading w) (γ : Weight) :
    hilb w ⊥ γ = Module.finrank ℂ (gradedPiece w γ) := by
  have := ProductAux.gradedPiece_finite w hw γ
  have hz : ((⊥ : Ideal (MvPolynomial σ ℂ)).restrictScalars ℂ).comap
      (gradedPiece w γ).subtype = ⊥ := by
    ext x
    change x.val = 0 ↔ x = 0
    simp
  unfold hilb
  rw [hz]
  simpa using (⊥ : Submodule ℂ (gradedPiece w γ)).finrank_quotient_add_finrank

namespace Resolution

/-- The dimension of the image of the map out of degree i in weight γ. For i = 0
it is the Hilbert function, since the augmentation is surjective. -/
private def imageDim (D : Resolution w I F) (γ : Weight) : ℕ → ℕ
  | 0 => hilb w I γ
  | i+1 => Module.finrank ℂ (LinearMap.range (D.d i γ))

/-- For a positive grading, the dimension of the weight γ part of the free module
in degree i is the sum of the dimensions of the images of the maps out of degrees
i and i + 1. -/
private theorem split_dim (D : Resolution w I F) (hw : IsPositiveGrading w)
    (γ : Weight) (i : ℕ) :
    ∑ j, hilb w ⊥ (γ - F.shift i j) = D.imageDim γ i + D.imageDim γ (i+1) := by
  have (δ : Weight) := ProductAux.gradedPiece_finite w hw δ
  simp_rw [hilb_zero w hw]
  rw [← Module.finrank_pi_fintype]
  cases i with
  | zero =>
    have h := LinearMap.finrank_range_add_finrank_ker (D.aug γ)
    rw [LinearMap.range_eq_top.mpr (D.onto γ), finrank_top, ← D.exact_zero] at h
    exact h.symm
  | succ i =>
    have h := LinearMap.finrank_range_add_finrank_ker (D.d i γ)
    rw [← D.exact_succ] at h
    exact h.symm

/-- For a positive grading, the Hilbert function of ℂ[z_σ]/I at γ is the sum over
i < b and generators j in degree i of (−1)^i times the Hilbert function of the
polynomial ring at γ minus the shift of j. -/
theorem hilb_eq_sum (D : Resolution w I F) (hw : IsPositiveGrading w) (γ : Weight) :
    (hilb w I γ : ℤ) = ∑ i ∈ range F.bound,
      ∑ j, (-1 : ℤ)^i * (hilb w ⊥ (γ - F.shift i j) : ℤ) := by
  have last := D.split_dim hw γ F.bound
  have hz : D.imageDim γ F.bound = 0 := by
    have : IsEmpty (Fin (F.rank F.bound)) := by rw [F.bounded _ le_rfl]; infer_instance
    rw [Fintype.sum_empty] at last
    omega
  let a (i : ℕ) : ℤ := (-1)^i * D.imageDim γ i
  have eq (i : ℕ) :
      ∑ j, (-1 : ℤ)^i * (hilb w ⊥ (γ - F.shift i j) : ℤ) = a i - a (i+1) := by
    rw [← mul_sum, ← Nat.cast_sum, D.split_dim hw, Nat.cast_add]
    dsimp [a]
    rw [pow_succ]
    ring
  simp_rw [eq]
  rw [sum_range_sub' a]
  have hzero : D.imageDim γ 0 = hilb w I γ := rfl
  simp [a, hz, hzero]

variable [DecidableEq σ]

/-- For a positive grading, the coefficient of e^γ in the K-polynomial of ℂ[z_σ]/I
is the sum of (−1)^i over the generators in homological degree i whose shift is
γ. The proof applies the alternating sum defining the K-polynomial to
`MacdonaldFlow.FreeTerms.Resolution.hilb_eq_sum`. The K-polynomial of the
polynomial ring is 1 at weight zero and 0 elsewhere. -/
theorem kPoly_eq_sum (D : Resolution w I F) (hw : IsPositiveGrading w) (γ : Weight) :
    kPoly w I γ = ∑ g ∈ F.generators,
      if γ = F.shift g.1 g.2 then (-1 : ℤ)^g.1 else 0 := by
  classical
  unfold kPoly
  simp_rw [D.hilb_eq_sum hw, mul_sum]
  rw [sum_comm, generators, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := StairTC.FreeAux.kPoly_bot w hw (γ - F.shift i j)
  simp only [sub_eq_zero] at h
  unfold kPoly at h
  simp_rw [mul_left_comm _ ((-1 : ℤ) ^ i) _]
  rw [← mul_sum]
  simp_rw [sub_right_comm γ _ (F.shift i j)]
  rw [h]
  simp

/-- For a positive grading and any field K with elements q and u, the K-polynomial
of ℂ[z_σ]/I evaluated at (q, u) is the sum over all generators of (−1)^i q^a u^b,
where i is the homological degree and (a, b) are the plane exponents of the
shift. The flow comparison takes q and t to be the generators q and t of ℚ(q, t) (`macQ`,
`macT`) and u = t⁻¹. -/
theorem kEval_eq_sum {K : Type*} [Field K] (D : Resolution w I F) (hw : IsPositiveGrading w)
    (q u : K) :
    kEval q u (kPoly w I) = ∑ g ∈ F.generators, F.signedMonomial q u g := by
  classical
  unfold kEval
  simp_rw [D.kPoly_eq_sum hw, Int.cast_sum, sum_mul]
  rw [finsum_sum_comm]
  · refine sum_congr rfl fun g _ => ?_
    rw [finsum_eq_single _ (F.shift g.1 g.2)]
    · simp [signedMonomial]
    · intro γ h
      simp [h]
  · intro g _
    apply (Set.finite_singleton (F.shift g.1 g.2)).subset
    intro γ h
    by_contra hx
    exact h (by simp [show γ ≠ F.shift g.1 g.2 from hx])

end Resolution
end FreeTerms
end MacdonaldFlow
