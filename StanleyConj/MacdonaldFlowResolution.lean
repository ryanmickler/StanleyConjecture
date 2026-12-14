import StanleyConj.UnionKPolyFree

/-!
# Free resolutions and the equivariant K-polynomial

We record a finite graded free resolution by its shifts and the maps on each graded
piece. The maps must come from a single polynomial-linear differential in each
homological degree. Exactness is imposed on all weights, including total degree.
The Hilbert series argument proves the Euler formula for the library's `Geo.kPoly`.
This is the algebra needed for the proposed flow construction in
`879bab1:notes/macdonald_flow_resolution.md`, §§1, 3–6.
-/

noncomputable section

open MvPolynomial Geo UnionCorr Finset

namespace MacdonaldFlow

/-- Characters of the plane torus together with ordinary polynomial degree. -/
abbrev Weight := TBasis →₀ ℤ

/-- Shifts of a finite list of graded free modules. Degrees start at zero.
The bound is exclusive and the ranks vanish from that point on. -/
structure FreeTerms where
  bound : ℕ
  rank : ℕ → ℕ
  bounded : ∀ i, bound ≤ i → rank i = 0
  shift : ∀ i, Fin (rank i) → Weight

namespace FreeTerms

/-- A generator records its homological degree and index in that degree. -/
abbrev Generator (F : FreeTerms) := Σ i, Fin (F.rank i)

/-- The finite set of all generators. -/
def generators (F : FreeTerms) : Finset F.Generator :=
  (range F.bound).sigma fun _ => univ

/-- The term of the Euler character from one generator at the physical torus.
The total-degree component is forgotten only at this evaluation. -/
def signedMonomial {K : Type*} [Field K] (F : FreeTerms) (q u : K) (g : F.Generator) : K :=
  (-1) ^ g.1 * q ^ F.shift g.1 g.2 .e1 * u ^ F.shift g.1 g.2 .e2

variable {σ : Type} (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ))

/-- The weight γ part of a shifted free module, in coordinates on its basis. -/
abbrev piece (F : FreeTerms) (i : ℕ) (γ : Weight) :=
  ∀ j : Fin (F.rank i), ↥(gradedPiece w (γ - F.shift i j))

/-- The weight γ part of the quotient ring in the definition of `Geo.hilb`. -/
abbrev quotientPiece (γ : Weight) :=
  ↥(gradedPiece w γ) ⧸ (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype

/-- Forget the weight restriction on a vector of polynomials. -/
def coordinates {F : FreeTerms} {i : ℕ} {γ : Weight} (x : F.piece w i γ) :
    Fin (F.rank i) → MvPolynomial σ ℂ := fun j => x j

/-- A finite graded free resolution of the quotient by I with ranks
and shifts given by F. In weight γ the j-th entry of term i is a
polynomial of weight γ − F.shift i j. Exactness is tested separately
at each refined weight, including ordinary degree.

The last two fields require polynomial-linear maps inducing the
specified maps simultaneously on all weights. These conditions
ensure that the piecewise complexes describe maps of free modules
and an augmentation to the actual quotient. -/
structure Resolution (F : FreeTerms) where
  /-- Augment the degree-zero free term in each weight γ to the
  corresponding piece of the quotient ring. -/
  aug : ∀ γ, F.piece w 0 γ →ₗ[ℂ] quotientPiece w I γ
  /-- The differential indexed by i maps term i + 1 to term i
  and preserves the refined weight. -/
  d : ∀ i γ, F.piece w (i+1) γ →ₗ[ℂ] F.piece w i γ
  /-- Every homogeneous class in the quotient has a lift of
  the same weight to term zero. -/
  onto : ∀ γ, Function.Surjective (aug γ)
  /-- In each weight the first differential generates exactly
  the relations among the images of the degree-zero generators. -/
  exact_zero : ∀ γ, LinearMap.range (d 0 γ) = LinearMap.ker (aug γ)
  /-- At every positive homological degree the boundaries
  equal the cycles in each weight. -/
  exact_succ : ∀ i γ, LinearMap.range (d (i+1) γ) = LinearMap.ker (d i γ)
  /-- One map over the polynomial ring induces all the augmentations.
  The equivalence tests equality with any homogeneous representative f
  of a class modulo I. -/
  aug_linear : ∃ a : (Fin (F.rank 0) → MvPolynomial σ ℂ) →ₗ[MvPolynomial σ ℂ]
      (MvPolynomial σ ℂ ⧸ I), ∀ γ (x : F.piece w 0 γ) (f : gradedPiece w γ),
      aug γ x = Submodule.Quotient.mk f ↔
        a (coordinates w x) = Ideal.Quotient.mk I f.val
  /-- For each i a single polynomial-linear map induces every
  weight component of the differential after forgetting the weight
  restriction on the coordinates. -/
  d_linear : ∀ i, ∃ δ : (Fin (F.rank (i+1)) → MvPolynomial σ ℂ) →ₗ[MvPolynomial σ ℂ]
      (Fin (F.rank i) → MvPolynomial σ ℂ), ∀ γ (x : F.piece w (i+1) γ),
      coordinates w (d i γ x) = δ (coordinates w x)

variable [Fintype σ] {w I} {F : FreeTerms}

/-- For the zero ideal, each quotient piece has the dimension of the polynomial piece. -/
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

/-- The dimension of the image going out of term i. At zero the image is the
entire quotient piece by surjectivity of the augmentation. -/
private def imageDim (D : Resolution w I F) (γ : Weight) : ℕ → ℕ
  | 0 => hilb w I γ
  | i+1 => Module.finrank ℂ (LinearMap.range (D.d i γ))

/-- Exactness writes the Hilbert function of a free term as the sum of the
dimensions of the two adjacent images. -/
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

/-- Alternating the ranks of the free pieces cancels all intermediate images. -/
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

/-- At each refined weight γ the K-polynomial of the quotient counts
generators shifted by γ with sign (−1)ⁱ in homological degree i.
Positivity of the grading makes the pieces finite dimensional.
Apply the ambient alternating subset sum to the Hilbert series
identity for the resolution. The zero ideal contributes a delta
at zero, which each free summand translates by its shift. -/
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

/-- Evaluate the Euler formula for a resolution in a positive grading
at the two plane characters q and u. The refined shifts first give
the coefficients in `kPoly_eq_sum`. Evaluation then forgets ordinary
degree and sums the signed monomials with multiplicity. The flow
comparison takes q = macQ and u = macT⁻¹. -/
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
