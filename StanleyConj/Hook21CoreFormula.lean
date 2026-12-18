import StanleyConj.Hook21CoreObserver
import StanleyConj.UnionMacEquivariant
import StanleyConj.UnionYnClassDEP
import StanleyConj.UnionDetColon

/-!
# The core formula for `ν = (2, 1^k)`, from the equivariant coefficient of the core

For an L-shaped triple `T = (μ, (2, 1^k); λ)` with `n` strip columns, its core is the staircase
triple `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`. The note
`notes/geometric_symmetries/equivariant_macdonald.md`, §6, states the core formula

`G_T(q, t) = ± q^i t^j F_T · G_{T_n}(q, t, ζ_T)`,

with `F_T` the exterior factor (`extProdMac`) and `G_{T_n}(q, t, ζ)` the equivariant Macdonald
coefficient of the core (`equivariantMacPair`) for the torus `S` of rank `2n` of `Y_n` times the
plane torus. It derives the formula from `kMacLink` and a description of the tangent cone of the
core with its torus action (§6.3). This file states that description as the explicit hypothesis
`CoreEquivariantK n` and proves the core formula from it.

**The hypothesis.** At `T_n` the tangent space of the union correspondence is cut out of the
tangent space of the product of the three Hilbert schemes by `n - 1` linear equations, of plane
weights `ε₁`, `ε₂` and `(r + 1) ε₂`, `r = 1, …, n - 3` (`union_correspondence_note.tex`, version of
7 December 2026, Corollary 6.3 (ii); `StairTC.stairEq`). The tangent cone is `TC_0 Y_n` times an
affine space, inside that tangent space (the staircase theorem of the same note, `GermStaircase`).
`CoreEquivariantK n` says that the tangent space of the product has coordinates
(`TangentCoordinates`) with a grading by the lattice `CoreL n` of `S` (`ConeGrading`) such that

* the grading restricts to the physical plane weights through `stairHom n` on the torus of `Y_n`
  (`coreSpec`), as in the staircase theorem;
* the `K`-polynomial of the cone is `∏_e (1 - e^{w_e}) · 𝒦(TC_0 Y_n)`, the product over the linear
  equations `e` with the characters `w_e` of `coreEqWeights`: `ε₁`, `ε₂` and `-χ_r`, with
  `χ_r := t_00 - ε₁ - (r + 1) ε₂`, each with total degree `1`.

The characters of the linear equations are a choice: scaling these coordinates preserves the
ideal of the cone, so any characters with the correct plane restriction would do. The note's
choice is the one whose values at the zeta characters are the observer weights
(`Hook21CoreObserver.lean`). The hypothesis is ours. `coreEquivariantK` (`Hook21CoreGrading.lean`)
proves that such a grading exists for every `n ≥ 3`.

**Proved here.**

* `evalEquivariantMacPair_core`: under the hypothesis on a grading `D`, for every additive `φ` from
  the weights of the torus of `Y_n` to plane weights with no total-degree part,
  `G_{T_n}(q, t, φ) = K_{T_n} · O(φ) · 𝒦(𝒫_n)(φ)`, with `K_{T_n}` the signed monomial of Claim K
  (`macClaimKFactor`), `O(φ)` the Euler product of the linear equations and `𝒦(𝒫_n)(φ)` as in
  `kEvalP`. It uses `kEval_TCY_at` and `YnClassEq n` (`ynClassEq_of_detColon`, `detColon`).
* `coreFormula`: the core formula at every L-shaped triple, from `kMacLink`, `obsChar_zeta_eq` and
  `evalEquivariantMacPair_core` at `φ = ζ_T` (`zetaHom`).

The deduction is ours.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical MacK StairTC

/-! ## The torus of the core -/

/-- The lattice of characters of the torus `S` of the core: `Wt n`, of the torus of rank `2n` of
`Y_n` (`GBasis n`), and the plane torus with the total degree (`TBasis`). -/
abbrev CoreL (n : ℕ) := GBasis n ⊕ TBasis

/-- The specialization of the characters of `S` that is `φ` on the torus of `Y_n` and the identity
on the plane torus and the total degree. -/
def coreSpec {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) : (CoreL n →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun l : CoreL n =>
    Sum.elim (fun b => φ (Finsupp.single b 1)) (fun b => Finsupp.single b 1) l).toAddMonoidHom

/-- The embedding of the lattice of `StairTC.wYR` (the torus of `Y_n` and the total degree) into
`CoreL n`. -/
def coreEmbed (n : ℕ) : (Option (GBasis n) →₀ ℤ) →+ (CoreL n →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun o => o.elim (Sum.inr TBasis.deg) Sum.inl

/-- A character of the torus of `Y_n` as a character of `S`. -/
def coreY {n : ℕ} (w : Wt n) : CoreL n →₀ ℤ := Finsupp.mapDomain Sum.inl w

/-- A plane weight `p` as a character of `S`, with total degree `1`. -/
def corePlane {n : ℕ} (p : TBasis →₀ ℤ) : CoreL n →₀ ℤ :=
  Finsupp.mapDomain Sum.inr p + Finsupp.single (Sum.inr TBasis.deg) 1

/-- The characters of the `n - 1` linear equations of the tangent space of the core: `ε₁`, `ε₂`,
and `-χ_r = (r + 1) ε₂ + ε₁ - t_00` for `r = 1, …, n - 3`, each with total degree `1`. Through
`stairHom n` they restrict to the plane weights `StairTC.stairEq n` of
`union_correspondence_note.tex`, Corollary 6.3 (ii). -/
def coreEqWeights (n : ℕ) [NeZero n] : Multiset (CoreL n →₀ ℤ) :=
  corePlane (wt2 1 0) ::ₘ corePlane (wt2 0 1) ::ₘ
    (Finset.Icc 1 (n - 3)).val.map fun r : ℕ => corePlane (wt2 1 ((r : ℤ) + 1)) - coreY (tt 0 0)

/-- **The equivariant description of the tangent cone of the core** (ours, §6.3 of the note), for
a grading `D` of tangent coordinates of `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)` by the torus `S`:
`D` restricts to the physical weights through `stairHom n`, and the `K`-polynomial of the cone
for `D` (`geometricKCharacter D`) is `∏_e (1 - e^{w_e}) · 𝒦(TC_0 Y_n)`, the product over the
characters `w_e` of the linear equations (`coreEqWeights`) and `𝒦(TC_0 Y_n)` for the torus of
`Y_n` and the total degree (`StairTC.wYR`), embedded in the lattice of `S`. -/
def IsCoreGrading (n : ℕ) [NeZero n]
    {A : TangentCoordinates (stair (n - 1)) (hook21 (n - 2)) (stair n)}
    (D : ConeGrading A (CoreL n)) : Prop :=
  D.physical = coreSpec (stairHom n) ∧
    kPoly D.weight A.coneIdeal =
      altSumM (coreEqWeights n) (kPush (coreEmbed n) (wYR n) (tangentConeIdeal (Yideal n)))

/-- **The equivariant tangent cone of the core** (ours): tangent coordinates of `T_n` with a
grading by the torus `S` as in `IsCoreGrading`. `coreEquivariantK` (`Hook21CoreGrading.lean`)
proves it for every `n ≥ 3` from the chain `windowGermTCw`, `KTT.hookModel`, `schurTCw` at `T_n`
(`coreChain`), in coordinates of the tangent space in which the torus of `Y_n` acts
diagonally. -/
def CoreEquivariantK (n : ℕ) [NeZero n] : Prop :=
  ∃ (A : TangentCoordinates (stair (n - 1)) (hook21 (n - 2)) (stair n))
    (D : ConeGrading A (CoreL n)), IsCoreGrading n D

/-! ## Lattice lemmas -/

theorem coreSpec_single_inl {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (b : GBasis n) (k : ℤ) :
    coreSpec φ (Finsupp.single (Sum.inl b) k) = φ (Finsupp.single b k) := by
  simp only [coreSpec, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    Sum.elim_inl]
  rw [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem coreSpec_single_inr {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (b : TBasis) (k : ℤ) :
    coreSpec φ (Finsupp.single (Sum.inr b) k) = Finsupp.single b k := by
  simp only [coreSpec, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    Sum.elim_inr]
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem coreSpec_coreY {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (w : Wt n) :
    coreSpec φ (coreY w) = φ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [coreY]
  | add f g hf hg => rw [coreY, Finsupp.mapDomain_add, map_add, map_add, ← coreY, ← coreY, hf, hg]
  | single b k => rw [coreY, Finsupp.mapDomain_single, coreSpec_single_inl]

theorem coreSpec_mapDomain_inr {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (p : TBasis →₀ ℤ) :
    coreSpec φ (Finsupp.mapDomain Sum.inr p) = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg]
  | single b k => rw [Finsupp.mapDomain_single, coreSpec_single_inr]

theorem coreSpec_corePlane {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (p : TBasis →₀ ℤ) :
    coreSpec φ (corePlane p) = addDeg p := by
  rw [corePlane, map_add, coreSpec_mapDomain_inr, coreSpec_single_inr, addDeg]

/-- Through `coreEmbed`, the specialization `coreSpec φ` is `rhoPhi φ`. -/
theorem coreSpec_coreEmbed {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) :
    (coreSpec φ).comp (coreEmbed n) = rhoPhi φ := by
  refine Finsupp.addHom_ext fun o k => ?_
  rw [AddMonoidHom.comp_apply, coreEmbed, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single]
  rcases o with _ | b
  · rw [Option.elim_none, coreSpec_single_inr, rhoPhi_single_none]
  · rw [Option.elim_some, coreSpec_single_inl, rhoPhi_single_some]

/-! ## Evaluation through a specialization -/

section Eval

variable {G : Type*} {F : Type*} [Field F]

/-- The evaluation of a function `f` on a lattice of characters through `ζ`, at `e^{ε₁} = u`,
`e^{ε₂} = v`: `Σ_γ f(γ) u^{ζ(γ)₁} v^{ζ(γ)₂}`. -/
def evalAt (u v : F) (ζ : (G →₀ ℤ) →+ (TBasis →₀ ℤ)) (f : (G →₀ ℤ) → ℤ) : F :=
  ∑ᶠ γ, (f γ : F) * (u ^ ζ γ TBasis.e1 * v ^ ζ γ TBasis.e2)

/-- `evalAt` of `D_w f` is `(1 - u^{ζ(w)₁} v^{ζ(w)₂}) · evalAt f` for a finitely supported `f`. -/
theorem evalAt_dOp (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (ζ : (G →₀ ℤ) →+ (TBasis →₀ ℤ))
    (w : G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    evalAt u v ζ (Geo.dOp w f) =
      (1 - u ^ ζ w TBasis.e1 * v ^ ζ w TBasis.e2) * evalAt u v ζ f := by
  have hs : (Function.support fun δ => f (δ - w)).Finite :=
    (hf.image (· + w)).subset fun δ hδ => ⟨δ - w, hδ, by simp⟩
  have h1 : (Function.support fun δ : G →₀ ℤ =>
      (f δ : F) * (u ^ ζ δ TBasis.e1 * v ^ ζ δ TBasis.e2)).Finite :=
    hf.subset fun δ hδ h => hδ (by simp [h])
  have h2 : (Function.support fun δ : G →₀ ℤ =>
      (f (δ - w) : F) * (u ^ ζ δ TBasis.e1 * v ^ ζ δ TBasis.e2)).Finite :=
    hs.subset fun δ hδ h => hδ (by simp [h])
  have hshift : ∑ᶠ δ : G →₀ ℤ, (f (δ - w) : F) * (u ^ ζ δ TBasis.e1 * v ^ ζ δ TBasis.e2) =
      ∑ᶠ δ : G →₀ ℤ, u ^ ζ w TBasis.e1 * v ^ ζ w TBasis.e2 *
        ((f δ : F) * (u ^ ζ δ TBasis.e1 * v ^ ζ δ TBasis.e2)) := by
    rw [← finsum_comp_equiv (Equiv.addRight w)]
    refine finsum_congr fun δ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, map_add, Finsupp.coe_add, Pi.add_apply,
      zpow_add₀ hu, zpow_add₀ hv]
    ring
  unfold evalAt
  simp only [Geo.dOp, Int.cast_sub, sub_mul]
  rw [finsum_sub_distrib h1 h2, hshift, ← mul_finsum' _ _ h1]
  ring

/-- `evalAt` of `∏_{w ∈ M} (1 - e^w) f` is `∏_{w ∈ M} (1 - u^{ζ(w)₁} v^{ζ(w)₂}) · evalAt f` for a
finitely supported `f`. -/
theorem evalAt_altSumM (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (ζ : (G →₀ ℤ) →+ (TBasis →₀ ℤ))
    (M : Multiset (G →₀ ℤ)) (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    evalAt u v ζ (altSumM M f) =
      (M.map fun w => 1 - u ^ ζ w TBasis.e1 * v ^ ζ w TBasis.e2).prod * evalAt u v ζ f := by
  induction M using Multiset.induction_on with
  | empty => rw [altSumM_zero, Multiset.map_zero, Multiset.prod_zero, one_mul]
  | cons a M ih =>
    rw [altSumM_cons, evalAt_dOp u v hu hv ζ a _ (altSumM_support_finite M f hf), ih,
      Multiset.map_cons, Multiset.prod_cons, mul_assoc]

end Eval

/-- `evalAt` of the image of `𝒦(TC_0 Y_n)` in the lattice of `S`, through `coreSpec φ`, is
`𝒦(𝒫_n)` through `φ` (`kEval_TCY_at`, with `YnClassEq n` from `detColon`). -/
theorem evalAt_kPush_TCY (n : ℕ) (hn : 3 ≤ n) (φ : Wt n →+ (TBasis →₀ ℤ))
    (hφ : ∀ γ, φ γ TBasis.deg = 0) :
    evalAt macQ macT⁻¹ (coreSpec φ) (kPush (coreEmbed n) (wYR n) (tangentConeIdeal (Yideal n))) =
      kEvalP n φ := by
  have hY : YnClassEq n := ynClassEq_of_detColon n hn (detColon n (by omega))
  have hpos : IsPositiveGrading (refineW TBasis.deg (fun m => φ (wY m))) :=
    isPositive_of_deg _ (refineW_deg _ (fun m => hφ _))
  have hk : kPoly (refineW TBasis.deg (fun m => φ (wY m))) (tangentConeIdeal (Yideal n)) =
      kPush (rhoPhi φ) (wYR n) (tangentConeIdeal (Yideal n)) := by
    rw [← kPoly_comp (wYR n) (rhoPhi φ) (wYR_positive n hn) (by rw [rhoPhi_wYR]; exact hpos)
      _ (TCY_homogeneous_wYR n), rhoPhi_wYR]
  have hfin := kPoly_support_finite (wYR n) (wYR_positive n hn) _ (TCY_homogeneous_wYR n)
  have h1 := kEval_TCY_at n hn hY φ hφ macQ macT⁻¹
  rw [hk] at h1
  rw [kEvalP, ← h1]
  unfold evalAt kEval kPush
  rw [finsum_push (coreEmbed n) _ hfin
      (fun δ => macQ ^ coreSpec φ δ TBasis.e1 * macT⁻¹ ^ coreSpec φ δ TBasis.e2)]
  simp_rw [mul_assoc]
  rw [finsum_push (rhoPhi φ) _ hfin (fun δ => macQ ^ δ TBasis.e1 * macT⁻¹ ^ δ TBasis.e2)]
  refine finsum_congr fun x => ?_
  rw [← AddMonoidHom.comp_apply (coreSpec φ) (coreEmbed n), coreSpec_coreEmbed]

/-! ## The equivariant coefficient of the core -/

/-- The core `T_n` has matching sizes: `|δ_n| = |δ_{n-1}| + |(2, 1^{n-2})|`. -/
theorem core_size (n : ℕ) (hn : 2 ≤ n) :
    (stair n).size = (stair (n - 1)).size + (hook21 (n - 2)).size :=
  stair_size_eq n hn

/-- **The equivariant coefficient of the core at a specialization** (ours, under the hypothesis
`IsCoreGrading`). For `n ≥ 3` and every additive `φ` from the weights of the torus of `Y_n` to
plane weights with no total-degree part,

`G_{T_n}(q, t, coreSpec φ) = K_{T_n} · ∏_e (1 - q^{w₁} t^{-w₂})|_{w = coreSpec φ (w_e)} · 𝒦(𝒫_n)(φ)`,

with `K_{T_n}` the signed monomial of Claim K (`macClaimKFactor`) and the product over the
characters `w_e` of the linear equations (`coreEqWeights`). -/
theorem evalEquivariantMacPair_core (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {A : TangentCoordinates (stair (n - 1)) (hook21 (n - 2)) (stair n)}
    (D : ConeGrading A (CoreL n)) (hD : IsCoreGrading n D) (φ : Wt n →+ (TBasis →₀ ℤ))
    (hφ : ∀ γ, φ γ TBasis.deg = 0) :
    evalEquivariantMacPair D (coreSpec φ) =
      macClaimKFactor (stair (n - 1)) (hook21 (n - 2)) (stair n) *
        ((coreEqWeights n).map fun w => kFac (coreSpec φ w)).prod * kEvalP n φ := by
  have hs := core_size n (by omega)
  have hfin : (Function.support (kPush (coreEmbed n) (wYR n) (tangentConeIdeal (Yideal n)))).Finite :=
    Geo.ClassWallsReverse.kPush_support_finite _ _ _ (kPoly_support_finite (wYR n) (wYR_positive n hn) _
      (TCY_homogeneous_wYR n))
  have hK : (Function.support (kPoly D.weight A.coneIdeal)).Finite :=
    kPoly_support_finite _ D.positive _ D.homogeneous
  have hsupp : (Function.support fun γ : CoreL n →₀ ℤ => (kPoly D.weight A.coneIdeal γ : QQt) *
      (macQ ^ coreSpec φ γ TBasis.e1 * macT⁻¹ ^ coreSpec φ γ TBasis.e2)).Finite :=
    hK.subset fun γ hγ h => hγ (by simp [h])
  have heval : evalEquivariantMacPair D (coreSpec φ) =
      macClaimKFactor (stair (n - 1)) (hook21 (n - 2)) (stair n) *
        evalAt macQ macT⁻¹ (coreSpec φ) (kPoly D.weight A.coneIdeal) := by
    unfold evalEquivariantMacPair evalAt
    rw [mul_finsum]
    refine finsum_congr fun γ => ?_
    rw [equivariantMacPair_apply D hs, mul_assoc]
  rw [heval, hD.2, evalAt_altSumM _ _ macQ_ne_zero (inv_ne_zero macT_ne_zero) _ _ _ hfin,
    evalAt_kPush_TCY n hn φ hφ, mul_assoc]
  rfl

/-- The Euler product of the linear equations of the core at `coreSpec φ`: the factors of `ε₁`,
`ε₂` and of `-(φ(t_00) - ε₁ - (r + 1) ε₂)`, `r = 1, …, n - 3`. -/
theorem prod_coreEqWeights (n : ℕ) [NeZero n] (φ : Wt n →+ (TBasis →₀ ℤ)) (h0 : 0 < n) :
    ((coreEqWeights n).map fun w => kFac (coreSpec φ w)).prod =
      kFac (wt2 1 0) * kFac (wt2 0 1) *
        ∏ r ∈ Finset.Icc 1 (n - 3), kFac (-(φ (tt ⟨0, h0⟩ ⟨0, h0⟩) - wt2 1 ((r : ℤ) + 1))) := by
  have h00 : (0 : Fin n) = ⟨0, h0⟩ := Fin.ext (by simp)
  rw [coreEqWeights, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.prod_cons, coreSpec_corePlane, coreSpec_corePlane, kFac_addDeg, kFac_addDeg,
    ← mul_assoc, Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  rw [Function.comp_apply, map_sub, coreSpec_corePlane, coreSpec_coreY, h00,
    show addDeg (wt2 1 ((r : ℤ) + 1)) - φ (tt ⟨0, h0⟩ ⟨0, h0⟩) =
      addDeg (-(φ (tt ⟨0, h0⟩ ⟨0, h0⟩) - wt2 1 ((r : ℤ) + 1))) by rw [addDeg, addDeg]; abel,
    kFac_addDeg]

/-- `zetaHom` has no total-degree part. -/
theorem zetaHom_deg (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (γ : Wt n) : zetaHom μ lam hn γ TBasis.deg = 0 :=
  ClassAux.gHom_deg _ _ _ (fun _ => by simp [wt2]) (fun _ => by simp [wt2]) (by simp [wt2]) γ

/-- **The core formula for `ν = (2, 1^k)`** (ours, under the hypothesis `IsCoreGrading`). At every
L-shaped triple `T = (μ, (2, 1^k); λ)` with `n` strip columns, and for every grading `D` of
tangent coordinates of the core `T_n` as in `IsCoreGrading`,

`G_T(q, t) = ± q^i t^j F_T · G_{T_n}(q, t, ζ_T)`,

with `F_T = extProdMac` the exterior factor and `ζ_T = coreSpec (zetaHom μ lam hn)` the zeta
characters on the torus of `Y_n` and the identity on the plane torus. The proof combines
`kMacLink` (`G_T = ± q^i t^j F_T O_T 𝒦(𝒫_n)(ζ_T)`), `evalEquivariantMacPair_core` and
`obsChar_zeta_eq` (the Euler product of the linear equations at `ζ_T` is `± q^i t^j O_T`). -/
theorem coreFormula (Q : YoungDiagram → SymFun QQt) (hQ : IsMacdonaldP macQ macT Q)
    (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n) (hL : LShaped μ lam k)
    [NeZero n] {A : TangentCoordinates (stair (n - 1)) (hook21 (n - 2)) (stair n)}
    (D : ConeGrading A (CoreL n)) (hD : IsCoreGrading n D) :
    ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      macPair macQ macT Q μ (hook21 k) lam =
        ε * macQ ^ i * macT ^ j * extProdMac μ lam hn k *
          evalEquivariantMacPair D (coreSpec (zetaHom μ lam hn)) := by
  have h3 : 3 ≤ n := by have := hL.2.2; rwa [hn] at this
  have h0 : 0 < n := by omega
  obtain ⟨ε, i, j, hε, hlink⟩ := kMacLink Q hQ μ lam k n hn hL
  obtain ⟨ε', i', j', hε', hobs⟩ := obsChar_zeta_eq μ lam hn hL h0
  have he := evalEquivariantMacPair_core n h3 D hD (zetaHom μ lam hn) (zetaHom_deg μ lam hn)
  rw [prod_coreEqWeights n _ h0, hobs] at he
  set K := macClaimKFactor (stair (n - 1)) (hook21 (n - 2)) (stair n)
  have hKm : SignedMono K := (SignedMono.neg_one_pow _).mul (signedMono_macMono _ _ _)
  have h1 : SignedMono ((ε : QQt) * macQ ^ i * macT ^ j) := ⟨ε, i, j, hε, rfl⟩
  have h2 : SignedMono ((ε' : QQt) * macQ ^ i' * macT ^ j') := ⟨ε', i', j', hε', rfl⟩
  have hm : SignedMono ((ε : QQt) * macQ ^ i * macT ^ j *
      (K * ((ε' : QQt) * macQ ^ i' * macT ^ j'))⁻¹) := h1.mul (hKm.mul h2).inv
  obtain ⟨ε'', i'', j'', hε'', hm'⟩ := hm
  refine ⟨ε'', i'', j'', hε'', ?_⟩
  have hK0 : K ≠ 0 := macClaimKFactor_ne_zero _ _ _
  have hε0 : (ε' : QQt) ≠ 0 := by rcases hε' with rfl | rfl <;> norm_num
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  rw [← hm', he, hlink]
  field_simp

end

end Zeta

end UnionCorr
