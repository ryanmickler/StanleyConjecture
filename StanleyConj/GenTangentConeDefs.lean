import StanleyConj.UnionConjectures
import StanleyConj.GeoStatements
import StanleyConj.UnionExplicit
import StanleyConj.UnionGrojnowskiProofs
import StanleyConj.GeoIdentification
import StanleyConj.GeoKPolyFinite
import StanleyConj.GeoInitial
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Tangent cones and equivariance for general triples: definitions and first lemmas

This file defines, for every triple `(μ, ν; λ)`, the weights of the torus `𝕋 = (ℂ^×)^2` on the
coordinates of the charts, the equivariance of isomorphisms of coordinate rings and the multidegree
of a function on the lattice of weights, and proves the first lemmas on them. The torus acts on
`ℂ^2` with the characters `ε₁` and `ε₂`. A weight is an element of `TBasis →₀ ℤ`, with the
coordinates `ε₁`, `ε₂` and the total degree.

**Sources.**
* M. Haiman, *t,q-Catalan numbers and the Hilbert scheme*, Discrete Math. 193 (1998), 201–224,
  Propositions 2.1 and 2.4, for the chart `U_μ` (through `UnionChart.lean`).
* H. Nakajima, *Lectures on Hilbert schemes of points on surfaces*, University Lecture Series 18,
  American Mathematical Society (1999), Proposition 5.8, p. 67, for `tangentWts`.
* A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161 (2005),
  arXiv:math/0110058v3, Definitions 1.2.2 and 1.2.3, for the `K`-polynomial and the multidegree.

* `IsEquivariant` (an isomorphism of quotients of polynomial rings that sends
  each coordinate to the class of a polynomial of the same weight), the weight `wt2 d e = d ε₁ + e ε₂`,
  and `tangentWts μ`, the tangent weights of `H_{|μ|}` at `I_μ`.
* `degGe k` (the polynomials all of whose monomials have total degree at
  least `k`), `refineW d w` (the weights `w` with the total degree added in the coordinate `d`),
  `truncDim w I γ k = dim (ℂ[z]/(I + 𝔪^k))_γ`, `altSumM M f` (the product `∏_{v ∈ M} (1 - e^v)`
  applied to `f`), `delta0`, `mdegF` (the multidegree of a function, so that
  `mdeg w I = mdegF (kPoly w I)`), `addDeg` (a weight refined by the total degree `1`), and
  `vtWts μ ν λ`, the tangent weights of the three Hilbert schemes.
* The lemmas on `wt2`, and the weights of the chart coordinates
  (`chartWt_deg`, `chartWt_ne_zero`, `wT_ne_zero`, `wT_deg`) and the homogeneity of the chart
  equations (`chartIdealT_homogeneous`, with `isHomogeneousIdeal_span`, `cellWt_step`, `genMat_hom`,
  `comm_hom`).
* The statement on the `K`-polynomial of the tangent space `V_T` of the chart
  (`TangentSpaceKPoly`, proved as `tangentSpaceKPoly` in `TangentSpaceProof.lean`), and small
  lemmas (`isPositive_of_deg`, `refineW_deg`,
  `addDeg_ne_zero`, `macQ_zpow_mul_ne_one`, `tangentWts_deg`, `tangentWts_ne_zero`, `vtWts_mem`,
  `wT'_ne_zero`, `evalJack_lin`).
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

noncomputable section

/-! ## Equivariant isomorphisms and the weights `wt2 d e` -/

/-- An isomorphism of quotients of polynomial rings is `𝕋`-equivariant when it sends each
coordinate to the class of a polynomial of the same weight. -/
def IsEquivariant {σ τ : Type*} (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) : Prop :=
  ∀ v : σ, ∃ g : MvPolynomial τ ℂ, IsWeightedHomogeneous wτ g (wσ v) ∧
    e (Ideal.Quotient.mk I (X v)) = Ideal.Quotient.mk J g

/-- The weight `d ε₁ + e ε₂`. -/
def wt2 (d e : ℤ) : TBasis →₀ ℤ := Finsupp.single .e1 d + Finsupp.single .e2 e

/-- The `ε₁`-coordinate of `wt2 d e` is `d`. -/
theorem wt2_e1 (d e : ℤ) : wt2 d e TBasis.e1 = d := by simp [wt2]

/-- The `ε₂`-coordinate of `wt2 d e` is `e`. -/
theorem wt2_e2 (d e : ℤ) : wt2 d e TBasis.e2 = e := by simp [wt2]

/-- `wt2 d e` has no total-degree part. -/
theorem wt2_deg (d e : ℤ) : wt2 d e TBasis.deg = 0 := by simp [wt2]

/-- `wt2 a b + wt2 c d = wt2 (a + c) (b + d)`, that is,
`(a ε₁ + b ε₂) + (c ε₁ + d ε₂) = (a + c) ε₁ + (b + d) ε₂`. -/
theorem wt2_add (a b c d : ℤ) : wt2 a b + wt2 c d = wt2 (a + c) (b + d) := by
  simp only [wt2, Finsupp.single_add]; abel

/-- `-wt2 a b = wt2 (-a) (-b)`. -/
theorem wt2_neg (a b : ℤ) : -wt2 a b = wt2 (-a) (-b) := by
  simp only [wt2, Finsupp.single_neg]; abel

/-- `wt2 a b - wt2 c d = wt2 (a - c) (b - d)`. -/
theorem wt2_sub (a b c d : ℤ) : wt2 a b - wt2 c d = wt2 (a - c) (b - d) := by
  rw [sub_eq_add_neg, wt2_neg, wt2_add]; ring_nf

/-- `k • wt2 a b = wt2 (k a) (k b)` for `k ∈ ℤ`. -/
theorem wt2_zsmul (k a b : ℤ) : k • wt2 a b = wt2 (k * a) (k * b) := by
  simp only [wt2, smul_add, Finsupp.smul_single, smul_eq_mul]

/-- `k • wt2 a b = wt2 (k a) (k b)` for `k ∈ ℕ`. -/
theorem wt2_nsmul (k : ℕ) (a b : ℤ) : k • wt2 a b = wt2 (k * a) (k * b) := by
  simp only [wt2, smul_add, Finsupp.smul_single, nsmul_eq_mul]

/-- `wt2 a b = 0` exactly when `a = b = 0`. -/
theorem wt2_eq_zero {a b : ℤ} : wt2 a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [wt2_e1] using congrArg (fun f => f TBasis.e1) h,
      by simpa [wt2_e2] using congrArg (fun f => f TBasis.e2) h⟩
  · rintro ⟨rfl, rfl⟩; simp [wt2]

/-- The tangent weights of `H_{|μ|}` at `I_μ`: `(arm b + 1) ε₁ - leg b ε₂` and
`-arm b ε₁ + (leg b + 1) ε₂` for the boxes `b` of `μ` (Nakajima, *Lectures*, Proposition 5.8,
p. 67, with `T_i = e^{ε_i}`, where Nakajima's `l(s)`, the number of boxes to the right of `s`, is
`arm` here, and `a(s)`, the number of boxes above `s`, is `leg` here). -/
def tangentWts (μ : YoungDiagram) : Multiset (TBasis →₀ ℤ) :=
  μ.cells.val.bind fun c =>
    {wt2 ((μ.arm c : ℤ) + 1) (-(μ.leg c : ℤ)), wt2 (-(μ.arm c : ℤ)) ((μ.leg c : ℤ) + 1)}

/-! ## Polynomial rings -/

section Defs

variable {σ G : Type*}

/-- The polynomials all of whose monomials have total degree at least `k`. -/
def degGe (k : ℕ) : Ideal (MvPolynomial σ ℂ) where
  carrier := {f | ∀ d ∈ f.support, k ≤ d.degree}
  add_mem' := by
    classical
    intro f g hf hg d hd
    rcases Finset.mem_union.mp (support_add hd) with h | h
    exacts [hf d h, hg d h]
  zero_mem' := by simp
  smul_mem' := by
    classical
    intro c f hf d hd
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul c f hd)
    rw [map_add Finsupp.degree]
    exact le_add_left (hf b hb)

/-- The weights `w` refined by the total degree in the coordinate `d`. -/
def refineW (d : G) (w : σ → G →₀ ℤ) : σ → G →₀ ℤ := fun m => w m + Finsupp.single d 1

/-- `dim (ℂ[z]/(I + 𝔪^k))_γ`: the degree-`γ` piece modulo its intersection with `I + degGe k`. -/
def truncDim (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) (k : ℕ) : ℕ :=
  Module.finrank ℂ
    (gradedPiece w γ ⧸ ((I ⊔ degGe k).restrictScalars ℂ).comap (gradedPiece w γ).subtype)

/-! ## Functions on the lattice -/

/-- `∏_{v ∈ M} (1 - e^v)` applied to `f`: `Σ_{T ≤ M} (-1)^{|T|} f(γ - Σ T)`, the sum over the
sub-multisets with multiplicity. -/
def altSumM (M : Multiset (G →₀ ℤ)) (f : (G →₀ ℤ) → ℤ) (γ : G →₀ ℤ) : ℤ :=
  (M.powerset.map fun T => (-1) ^ Multiset.card T * f (γ - T.sum)).sum

/-- The function `e^0`. -/
def delta0 [DecidableEq G] : (G →₀ ℤ) → ℤ := fun γ => if γ = 0 then 1 else 0

open Classical in
/-- The multidegree of a function `f`: `(-1)^c / c! · mom f c`, where
`mom f c = Σ_γ f(γ) (lin γ)^c` is the `c`-th moment of `f` (`GeoMoments.lean`), `lin γ` is the
linear form of the weight `γ`, and `c` is the least index with a nonzero moment, and `0` if there
is none. `mdeg w I = mdegF (kPoly w I)`. -/
def mdegF (f : (G →₀ ℤ) → ℤ) : MvPolynomial G ℚ :=
  if h : ∃ k, mom f k ≠ 0 then
    ((-1 : ℚ) ^ Nat.find h / (Nat.find h).factorial) • mom f (Nat.find h)
  else 0

/-- The multidegree of `I` for the weights `w` is the multidegree `mdegF` of its `K`-polynomial
([KM05, Def. 1.2.3], Knutson–Miller, see `GeoMultidegree.lean`). This holds by definition. -/
theorem mdeg_eq_mdegF [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) : mdeg w I = mdegF (kPoly w I) := rfl

end Defs

/-! ## Weights of triples -/

/-- The tangent weights `V_T` of a triple: those of the three Hilbert schemes. -/
def vtWts (μ ν lam : YoungDiagram) : Multiset (TBasis →₀ ℤ) :=
  tangentWts μ + tangentWts ν + tangentWts lam

/-- A weight refined by the total degree `1`. -/
def addDeg (γ : TBasis →₀ ℤ) : TBasis →₀ ℤ := γ + Finsupp.single TBasis.deg 1

/-! ## Charts -/

/-- The weight of a coordinate of a chart has no total-degree part. -/
theorem chartWt_deg (μ : YoungDiagram) (v : ChartVar μ) : chartWt μ v TBasis.deg = 0 := by
  obtain ⟨⟨d, ⟨b, hb⟩, ⟨c, hc⟩⟩, hs⟩ := v
  cases d <;> simp [chartWt, dirWt, cellWt, Finsupp.single_apply]

/-! ## Homogeneity of the chart equations -/

/-- An ideal spanned by weighted homogeneous polynomials is homogeneous. -/
theorem isHomogeneousIdeal_span {σ G : Type*} (w : σ → G →₀ ℤ) (S : Set (MvPolynomial σ ℂ))
    (hS : ∀ f ∈ S, ∃ d, IsWeightedHomogeneous w f d) : IsHomogeneousIdeal w (Ideal.span S) := by
  classical
  letI := weightedGradedAlgebra ℂ w
  intro f hf γ
  have h := Ideal.homogeneous_span (weightedHomogeneousSubmodule ℂ w) S
    (fun x hx => by
      obtain ⟨d, hd⟩ := hS x hx
      exact ⟨d, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr hd⟩) γ hf
  rwa [show (DirectSum.decompose (weightedHomogeneousSubmodule ℂ w) f γ : MvPolynomial σ ℂ) =
    weightedHomogeneousComponent w γ f from weightedDecomposition.decompose'_apply ℂ w f γ] at h

/-- The weight of the cell `step d c` is that of `c` plus that of `d`. -/
theorem cellWt_step (d : Dir) (c : ℕ × ℕ) : cellWt (step d c) = dirWt d + cellWt c := by
  cases d <;> simp only [step, cellWt, dirWt, Nat.cast_add, Nat.cast_one, Finsupp.single_add] <;>
    abel

/-- The entry `(b, c)` of the matrix of `d` is homogeneous of weight
`dirWt d + cellWt c - cellWt b`. -/
theorem genMat_hom (μ : YoungDiagram) (d : Dir) (b c : Cell μ) :
    IsWeightedHomogeneous (chartWt μ) (genMat μ d b c) (dirWt d + cellWt c.1 - cellWt b.1) := by
  unfold genMat mulMat
  split_ifs with h h'
  · rw [h', cellWt_step, sub_self]; exact isWeightedHomogeneous_one _ _
  · exact isWeightedHomogeneous_zero _ _ _
  · exact isWeightedHomogeneous_X _ _ _

/-- The entry `(b, c)` of `XY - YX` is homogeneous of weight
`dirWt x + dirWt y + cellWt c - cellWt b`. -/
theorem comm_hom (μ : YoungDiagram) (b c : Cell μ) :
    IsWeightedHomogeneous (chartWt μ)
      ((genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x) b c)
      (dirWt .x + dirWt .y + cellWt c.1 - cellWt b.1) := by
  rw [← mem_weightedHomogeneousSubmodule, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_)
    (Submodule.sum_mem _ fun k _ => ?_) <;> rw [mem_weightedHomogeneousSubmodule]
  · convert (genMat_hom μ .x b k).mul (genMat_hom μ .y k c) using 1; abel
  · convert (genMat_hom μ .y b k).mul (genMat_hom μ .x k c) using 1; abel

/-- The weight of every coordinate of the chart `U_μ` is nonzero. -/
theorem chartWt_ne_zero (μ : YoungDiagram) (v : ChartVar μ) : chartWt μ v ≠ 0 := by
  obtain ⟨⟨d, ⟨b, hb⟩, ⟨c, hc⟩⟩, hs⟩ := v
  intro h
  have h1 := congrArg (fun f => f TBasis.e1) h
  have h2 := congrArg (fun f => f TBasis.e2) h
  cases d <;>
    simp [chartWt, dirWt, cellWt, Finsupp.single_apply] at h1 h2 hs
  · apply hs
    have : step .x c = b := Prod.ext (by simp [step]; omega) (by simp [step]; omega)
    rw [this]; exact hb
  · apply hs
    have : step .y c = b := Prod.ext (by simp [step]; omega) (by simp [step]; omega)
    rw [this]; exact hb

/-- The weight `wT` of every chart coordinate of a triple is nonzero. -/
theorem wT_ne_zero (μ ν lam : YoungDiagram) (v : TVar μ ν lam) : wT μ ν lam v ≠ 0 := by
  rcases v with v | v | v <;> exact chartWt_ne_zero _ v

/-- The weight `wT` of every chart coordinate of a triple has no total-degree part. -/
theorem wT_deg (μ ν lam : YoungDiagram) (v : TVar μ ν lam) : wT μ ν lam v TBasis.deg = 0 := by
  rcases v with v | v | v <;> exact chartWt_deg _ v

/-- The ideal of the chart equations of `H_{|μ|} × H_{|ν|} × H_{|λ|}` at `I_T` (the commutators
`XY - YX` of the three charts) is homogeneous for the weights `wT`. -/
theorem chartIdealT_homogeneous (μ ν lam : YoungDiagram) :
    IsHomogeneousIdeal (wT μ ν lam) (chartIdealT μ ν lam) := by
  unfold chartIdealT chartIdeal
  simp only [Ideal.map_span, ← Ideal.span_union]
  apply isHomogeneousIdeal_span
  rintro f ((⟨g, ⟨p, rfl⟩, rfl⟩ | ⟨g, ⟨p, rfl⟩, rfl⟩) | ⟨g, ⟨p, rfl⟩, rfl⟩)
  · exact ⟨_, ProductAux.isWeightedHomogeneous_rename _ _ (comm_hom μ p.1 p.2)⟩
  · exact ⟨_, ProductAux.isWeightedHomogeneous_rename _ _ (comm_hom ν p.1 p.2)⟩
  · exact ⟨_, ProductAux.isWeightedHomogeneous_rename _ _ (comm_hom lam p.1 p.2)⟩

/-! ## The tangent space of the chart -/

/-- The `K`-polynomial of the tangent space `V_T` of the chart, in the chart space `A_T`:
`𝒦(V_T) · ∏_{v ∈ V_T} (1 - e^v) = ∏_{v ∈ A_T} (1 - e^v)`, in the grading by `𝕋` and the total
degree. Proved as `tangentSpaceKPoly` in `TangentSpaceProof.lean`. -/
def TangentSpaceKPoly : Prop :=
  ∀ μ ν lam : YoungDiagram,
    altSumM ((vtWts μ ν lam).map addDeg) (kTS μ ν lam) =
      altSumM ((Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam)) delta0

/- `TangentSpaceKPoly` is proved as `tangentSpaceKPoly` in `TangentSpaceProof.lean` (9 December
2026), from `WGA.initialChart` (the tangent cone of one chart is the linear space `tanSpace μ`),
`WGA.coordChar_tanSpace` (its weights), and `WGA.lowFormDisjoint` (tangent cones of ideals in
disjoint variables). -/

/-! ## Small lemmas -/

/-- A grading in which every coordinate has total-degree part `1` is positive. -/
theorem isPositive_of_deg {σ : Type*} (w : σ → TBasis →₀ ℤ) (h : ∀ m, w m TBasis.deg = 1) :
    IsPositiveGrading w :=
  ⟨Finsupp.applyAddHom TBasis.deg, fun m => by simp [h m]⟩

/-- If no weight `w m` has a total-degree part, then the refined weight `refineW TBasis.deg w m` has
total-degree part `1`. -/
theorem refineW_deg {σ : Type*} (w : σ → TBasis →₀ ℤ) (h : ∀ m, w m TBasis.deg = 0) (m : σ) :
    refineW TBasis.deg w m TBasis.deg = 1 := by
  simp [refineW, h m]

/-- A weight `γ` without total-degree part, refined by the total degree `1`, is nonzero. -/
theorem addDeg_ne_zero (γ : TBasis →₀ ℤ) (h : γ TBasis.deg = 0) : addDeg γ ≠ 0 := by
  intro h0
  have := congrArg (fun x => x TBasis.deg) h0
  simp [addDeg, h] at this

/-- Every weight `wT'` of a chart coordinate of a triple (the weight by `𝕋` and the total degree)
is nonzero. -/
theorem wT'_ne_zero (μ ν lam : YoungDiagram) :
    ∀ v ∈ (Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam), v ≠ 0 := by
  intro v hv h0
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
  have := congrArg (fun γ => γ TBasis.deg) h0
  simp [wT', wT_deg] at this

/-- The evaluation `evalJack` (`ε₁ = α`, `ε₂ = -1`, total degree `0`) of the linear form of a
weight `γ` is `γ(ε₁) α - γ(ε₂)`. -/
theorem evalJack_lin (γ : TBasis →₀ ℤ) :
    evalJack (lin γ) = (γ TBasis.e1 : RatFunc ℚ) * jackAlpha - (γ TBasis.e2 : RatFunc ℚ) := by
  induction γ using Finsupp.induction_linear with
  | zero => simp [Moments.lin_zero]
  | add f g hf hg =>
    rw [JackPoly.lin_add, map_add, hf, hg, Finsupp.add_apply, Finsupp.add_apply]
    push_cast; ring
  | single b k =>
    have : lin (Finsupp.single b k) = C (k : ℚ) * X b := by
      simp [lin, Finsupp.sum_single_index]
    rw [this]
    rcases b <;> simp [evalJack]

/-- No tangent weight of `H_{|μ|}` at `I_μ` has a total-degree part. -/
theorem tangentWts_deg (μ : YoungDiagram) : ∀ γ ∈ tangentWts μ, γ TBasis.deg = 0 := by
  intro γ hγ
  obtain ⟨c, -, hc⟩ := Multiset.mem_bind.mp hγ
  rcases Multiset.mem_cons.mp hc with rfl | hc
  · simp [wt2]
  · rw [Multiset.mem_singleton] at hc
    subst hc
    simp [wt2]

/-- Every tangent weight of `H_{|μ|}` at `I_μ` is nonzero. -/
theorem tangentWts_ne_zero (μ : YoungDiagram) : ∀ γ ∈ tangentWts μ, γ ≠ 0 := by
  intro γ hγ h0
  obtain ⟨c, -, hc⟩ := Multiset.mem_bind.mp hγ
  rcases Multiset.mem_cons.mp hc with rfl | hc
  · have := congrArg (fun x => x TBasis.e1) h0
    simp [wt2] at this
    omega
  · rw [Multiset.mem_singleton] at hc
    subst hc
    have := congrArg (fun x => x TBasis.e2) h0
    simp [wt2] at this
    omega

/-- Every tangent weight `γ` of a triple (a weight of `V_T`) is nonzero and has no total-degree
part. -/
theorem vtWts_mem (μ ν lam : YoungDiagram) (γ : TBasis →₀ ℤ) (hγ : γ ∈ vtWts μ ν lam) :
    γ TBasis.deg = 0 ∧ γ ≠ 0 := by
  rcases Multiset.mem_add.mp hγ with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · exact ⟨tangentWts_deg μ γ h, tangentWts_ne_zero μ γ h⟩
    · exact ⟨tangentWts_deg ν γ h, tangentWts_ne_zero ν γ h⟩
  · exact ⟨tangentWts_deg lam γ h, tangentWts_ne_zero lam γ h⟩

/-- `q^a t^{-b} ≠ 1` in `ℚ(q, t)` for integers `a`, `b`, not both `0`. -/
theorem macQ_zpow_mul_ne_one (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : macQ ^ a * macT⁻¹ ^ b ≠ 1 := by
  set φ := algebraMap (MvPolynomial (Fin 2) ℚ) QQt
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hq : macQ ≠ 0 := by
    rw [macQ, ne_eq, map_eq_zero_iff _ hinj]; exact X_ne_zero 0
  have ht : macT ≠ 0 := by
    rw [macT, ne_eq, map_eq_zero_iff _ hinj]; exact X_ne_zero 1
  intro h1
  have key : ∀ a₁ a₂ c₁ c₂ : ℕ, macQ ^ a₁ * macT ^ c₁ = macQ ^ a₂ * macT ^ c₂ →
      a₁ = a₂ ∧ c₁ = c₂ := by
    intro a₁ a₂ c₁ c₂ he
    have e2 : (X 0 ^ a₁ * X 1 ^ c₁ : MvPolynomial (Fin 2) ℚ) = X 0 ^ a₂ * X 1 ^ c₂ := by
      apply hinj
      simpa [map_mul, map_pow, macQ, macT] using he
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, X_pow_eq_monomial,
      X_pow_eq_monomial, monomial_mul, one_mul] at e2
    have e3 := monomial_left_injective (one_ne_zero (α := ℚ)) e2
    have f0 := congrArg (fun d => d 0) e3
    have f1 := congrArg (fun d => d 1) e3
    simp at f0 f1
    exact ⟨f0, f1⟩
  -- `q^a t^{-b} = 1` gives `q^{a⁺} t^{b⁻} = q^{a⁻} t^{b⁺}`
  have h2 : macQ ^ a.toNat * macT ^ (-b).toNat = macQ ^ (-a).toNat * macT ^ b.toNat := by
    have e1 : (macQ ^ a.toNat : QQt) = macQ ^ a * macQ ^ (-a).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq]
      congr 1
      omega
    have e2 : (macT ^ (-b).toNat : QQt) = macT⁻¹ ^ b * macT ^ b.toNat := by
      rw [inv_zpow', ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ht]
      congr 1
      omega
    rw [e1, e2]
    calc macQ ^ a * macQ ^ (-a).toNat * (macT⁻¹ ^ b * macT ^ b.toNat)
        = (macQ ^ a * macT⁻¹ ^ b) * (macQ ^ (-a).toNat * macT ^ b.toNat) := by ring
      _ = _ := by rw [h1, one_mul]
  obtain ⟨k1, k2⟩ := key _ _ _ _ h2
  omega

end

end UnionCorr
