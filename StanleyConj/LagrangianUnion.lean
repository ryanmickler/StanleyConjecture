import StanleyConj.LagrangianLimit
import StanleyConj.SmoothLagUnion
import StanleyConj.SmoothOneHook
import StanleyConj.UnionKPolyRegrade

/-!
# The tangent cone of the union correspondence is isotropic

For partitions `μ`, `ν`, `λ` with `|λ| = |μ| + |ν|`, let `𝔏` be the closure of the set of triples
`(I₁, I₂, I₁ ∩ I₂)` with `I₁ + I₂ = ℂ[x, y]` in the chart at the fixed point of the triple
(`unionIdeal`). The form `sympT = ω_μ + ω_ν - ω_λ` vanishes on the tangent spaces of `𝔏` at these
triples (`SmoothLag.sympT_eq_zero_of_mem_unionSet`). Here we prove that `sympT` vanishes on every
component of the tangent cone of `𝔏` at the fixed point
(`isNullOn_of_mem_minimalPrimes_tangentConeIdeal`).

**The proof.** Let `h_a` be the horizontal weight of the coordinate `z_a`, the coefficient of `ε₁`.
The form `sympT` has weight `ε₁ + ε₂`, so `h_a + h_b = 1` for each pair of coordinates with
`sympT(e_a, e_b) ≠ 0`. The torus preserves `𝔏`, so the vector field `Σ h_a z_a ∂_a` is tangent to
`𝔏`, and the form `Σ h_a sympT(e_a, e_b) z_a dz_b` vanishes on `𝔏` (`isNullOn_unionIdeal`). By
`isNullOn_of_mem_minimalPrimes_initSpan` for the weight `1` on every coordinate, this form and the
function `Σ h_a sympT(e_a, e_b) z_a z_b` vanish on every component of the tangent cone. The
antisymmetric part of the matrix `h_a sympT(e_a, e_b)` is the matrix of `sympT`.

`IsNullOn.of_comap` transports the condition along a linear parametrization.
-/

open MvPolynomial Geo

namespace UnionCorr.Lagrangian

noncomputable section

section Linear

variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- **Linear substitutions.** Let `ρ : ℂ[σ] → ℂ[τ]` be the surjective homomorphism with
`ρ(X_i) = Σ_u R_{iu} X_u`. If the form with matrix `B` vanishes on the zero set of `ρ⁻¹(Q)`, then
the form with matrix `Rᵀ B R` vanishes on the zero set of `Q`. -/
theorem IsNullOn.of_comap (ρ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hρ : Function.Surjective ρ) (R : σ → τ → ℂ) (hR : ∀ i, ρ (X i) = ∑ u, C (R i u) * X u)
    {B : σ → σ → ℂ} {Q : Ideal (MvPolynomial τ ℂ)}
    (h : IsNullOn B (Q.comap (ρ : MvPolynomial σ ℂ →+* MvPolynomial τ ℂ))) :
    IsNullOn (fun u w => ∑ a, ∑ b, R a u * B a b * R b w) Q := by
  classical
  intro v hv
  choose v' hv' using fun i => hρ (∑ u, C (R i u) * v u)
  -- The chain rule for the vector field `v'`.
  have hchain : ∀ f, ρ (mkDerivation ℂ v' f) = mkDerivation ℂ v (ρ f) := by
    intro f
    have h1 : IsDerAlong ρ (ρ.toLinearMap ∘ₗ (mkDerivation ℂ v' : MvPolynomial σ ℂ →ₗ[ℂ] _)) :=
      fun a b => by
        change ρ (mkDerivation ℂ v' (a * b)) = ρ a * ρ (mkDerivation ℂ v' b) +
          ρ b * ρ (mkDerivation ℂ v' a)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    have h2 : IsDerAlong ρ ((mkDerivation ℂ v : MvPolynomial τ ℂ →ₗ[ℂ] _) ∘ₗ ρ.toLinearMap) :=
      fun a b => by
        change mkDerivation ℂ v (ρ (a * b)) = ρ a * mkDerivation ℂ v (ρ b) +
          ρ b * mkDerivation ℂ v (ρ a)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine (h1.apply_eq f).trans (Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
      (h2.apply_eq f).symm)
    change _ * ρ (mkDerivation ℂ v' (X b)) = _ * mkDerivation ℂ v (ρ (X b))
    rw [mkDerivation_X, hv', hR, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    rw [Derivation.leibniz, mkDerivation_X, derivation_C, smul_zero, add_zero, smul_eq_mul]
  have h1 := h v' fun f hf => by
    rw [Ideal.mem_comap] at hf ⊢
    exact (hchain f).symm ▸ hv _ hf
  rw [Ideal.mem_comap] at h1
  refine (congrArg (· ∈ Q) ?_).mp h1
  change ρ _ = _
  simp only [map_sum, map_mul, algHom_C, hR, hv', Finset.mul_sum, Finset.sum_mul]
  simp only [algebraMap_eq]
  -- Interchange the sums.
  have h2 : ∀ a b : σ, ∑ w : τ, ∑ u : τ, (C (B a b) : MvPolynomial τ ℂ) * (C (R a u) * X u) *
      (C (R b w) * v w) = ∑ u : τ, ∑ w : τ, C (R a u) * C (B a b) * C (R b w) * X u * v w := by
    intro a b
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
  simp only [h2]
  calc ∑ a, ∑ b, ∑ u, ∑ w, (C (R a u) * C (B a b) * C (R b w) * X u * v w : MvPolynomial τ ℂ)
      = ∑ a, ∑ u, ∑ b, ∑ w, C (R a u) * C (B a b) * C (R b w) * X u * v w :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ u, ∑ a, ∑ b, ∑ w, C (R a u) * C (B a b) * C (R b w) * X u * v w := Finset.sum_comm
    _ = ∑ u, ∑ a, ∑ w, ∑ b, C (R a u) * C (B a b) * C (R b w) * X u * v w :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ u, ∑ w, ∑ a, ∑ b, C (R a u) * C (B a b) * C (R b w) * X u * v w :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := rfl

end Linear

open StanleySmooth WGA

variable {μ ν lam : YoungDiagram}

variable (μ ν lam) in
/-- The matrix of `sympT` in the coordinates of the chart. -/
def chartForm (a b : TVar μ ν lam) : ℂ := sympT μ ν lam (Pi.single a 1) (Pi.single b 1)

/-- `sympT(z, z') = Σ_{a,b} chartForm(a, b) z_a z'_b`. -/
theorem sympT_eq_sum (z z' : TVar μ ν lam → ℂ) :
    sympT μ ν lam z z' = ∑ a, ∑ b, chartForm μ ν lam a b * z a * z' b := by
  rw [← sympL_apply]
  conv_lhs => rw [pi_eq_sum_univ' z, pi_eq_sum_univ' z']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [chartForm, ← sympL_apply]
  ring

/-- The matrix of `sympT` is antisymmetric. -/
theorem chartForm_antisymm (a b : TVar μ ν lam) :
    chartForm μ ν lam a b = -chartForm μ ν lam b a := sympT_antisymm _ _

/-- The two weights of a pair of coordinates that `sympT` pairs add up to `ε₁ + ε₂`. -/
theorem wT_add_of_chartForm_ne_zero {a b : TVar μ ν lam} (h : chartForm μ ν lam a b ≠ 0) :
    wT μ ν lam a + wT μ ν lam b = wt2 1 1 := by
  have hs : ∀ c : TVar μ ν lam, (Pi.single c 1 : TVar μ ν lam → ℂ) ∈
      wtPiece (wT μ ν lam) (wT μ ν lam c) := by
    intro c i hi
    exact Pi.single_eq_of_ne (fun hic : i = c => hi (congrArg _ hic)) _
  by_contra hne
  exact h (sympT_eq_zero_of_wt (hs a) (hs b) hne)

/-- The horizontal weights of a pair of coordinates that `sympT` pairs add up to `1`. -/
theorem horizontal_add_of_chartForm_ne_zero {a b : TVar μ ν lam}
    (h : chartForm μ ν lam a b ≠ 0) :
    wT μ ν lam a TBasis.e1 + wT μ ν lam b TBasis.e1 = 1 := by
  have h1 := congrArg (fun γ : TBasis →₀ ℤ => γ TBasis.e1) (wT_add_of_chartForm_ne_zero h)
  simpa [wt2_e1] using h1

/-- **Euler's identity for an integral weight.** For a polynomial `f` of weight `γ`,
`Σ_i w_i(g) X_i ∂_i f = γ(g) f`. -/
theorem sum_weight_mul_pderiv {σ G : Type} [Fintype σ] (w : σ → G →₀ ℤ) (g : G) {γ : G →₀ ℤ}
    {f : MvPolynomial σ ℂ} (hf : IsWeightedHomogeneous w f γ) :
    ∑ i, C ((w i g : ℤ) : ℂ) * X i * pderiv i f = C ((γ g : ℤ) : ℂ) * f := by
  classical
  have h1 : ∀ d : σ →₀ ℕ, ∀ r : ℂ, ∑ i, C ((w i g : ℤ) : ℂ) * X i * pderiv i (monomial d r) =
      C (((Finsupp.weight w d) g : ℤ) : ℂ) * monomial d r := by
    intro d r
    have h2 : ∀ i, C ((w i g : ℤ) : ℂ) * X i * pderiv i (monomial d r) =
        C ((d i : ℂ) * ((w i g : ℤ) : ℂ)) * monomial d r := by
      intro i
      rw [mul_assoc, X_mul_pderiv_monomial, nsmul_eq_mul, C_mul, ← C_eq_coe_nat]
      ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, ← map_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum, Finset.mul_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [h1, hf (mem_support_iff.1 hd)]

/-- The vector field `Σ h_i z_i ∂_i` of a one-parameter subgroup of the torus preserves every
homogeneous ideal. -/
theorem mkDerivation_mem_of_isHomogeneousIdeal {σ G : Type} [Fintype σ] (w : σ → G →₀ ℤ) (g : G)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) {f : MvPolynomial σ ℂ}
    (hf : f ∈ I) : mkDerivation ℂ (fun i => C ((w i g : ℤ) : ℂ) * X i) f ∈ I := by
  classical
  have h1 : ∀ γ, mkDerivation ℂ (fun i => C ((w i g : ℤ) : ℂ) * X i)
      (weightedHomogeneousComponent w γ f) ∈ I := by
    intro γ
    rw [mkDerivation_eq_sum]
    have h2 := sum_weight_mul_pderiv w g (weightedHomogeneousComponent_isWeightedHomogeneous γ f)
    rw [Finset.sum_congr rfl fun i _ => mul_comm (pderiv i _) _, h2]
    exact I.mul_mem_left _ (hI f hf γ)
  rw [← finsum_weightedHomogeneousComponent w f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f), map_sum]
  exact Ideal.sum_mem _ fun γ _ => h1 γ

/-- Let `P` be a minimal prime of the vanishing ideal of a set `S`. A polynomial that vanishes at
the points of `S` in the zero set of `P` lies in `P`. -/
theorem mem_of_forall_mem {σ : Type} [Finite σ] {S : Set (σ → ℂ)} {P : Ideal (MvPolynomial σ ℂ)}
    (hP : P ∈ (vanishingIdeal ℂ S).minimalPrimes) {g : MvPolynomial σ ℂ}
    (h : ∀ p ∈ S, (∀ f ∈ P, eval p f = 0) → eval p g = 0) : g ∈ P := by
  classical
  have hPp : P.IsPrime := hP.isPrime
  have h1 : ∀ P' : Ideal (MvPolynomial σ ℂ), ∃ f, P' ∈ (vanishingIdeal ℂ S).minimalPrimes →
      P' ≠ P → f ∈ P' ∧ f ∉ P := by
    intro P'
    by_cases hP' : P' ∈ (vanishingIdeal ℂ S).minimalPrimes ∧ P' ≠ P
    · have hle : ¬ P' ≤ P := fun hle => hP'.2 (le_antisymm hle (hP.2 hP'.1.1 hle))
      obtain ⟨f, hf, hfP⟩ := Set.not_subset.1 hle
      exact ⟨f, fun _ _ => ⟨hf, hfP⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hP'⟩
  choose f hf using h1
  have hfin : (vanishingIdeal ℂ S).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  let s := hfin.toFinset.erase P
  have hmem : (∏ P' ∈ s, f P') * g ∈ vanishingIdeal ℂ S := by
    rw [mem_vanishingIdeal_iff]
    intro p hp
    have hle : vanishingIdeal ℂ S ≤ RingHom.ker (eval p) := fun q hq =>
      (mem_vanishingIdeal_iff.1 hq) p hp
    have : (RingHom.ker (eval p)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P', hP', hP'p⟩ := Ideal.exists_minimalPrimes_le hle
    change eval p _ = 0
    rw [map_mul]
    by_cases hPP' : P' = P
    · subst hPP'
      rw [h p hp fun q hq => hP'p hq, mul_zero]
    · have h2 : eval p (f P') = 0 := hP'p (hf P' hP' hPP').1
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hPP', hfin.mem_toFinset.2 hP'⟩) h2,
        zero_mul]
  refine (hPp.mem_or_mem (hP.le hmem)).resolve_left fun h2 => ?_
  obtain ⟨P', hP', hfP⟩ := hPp.prod_mem_iff.1 h2
  obtain ⟨hne, hP'⟩ := Finset.mem_erase.1 hP'
  exact (hf P' (hfin.mem_toFinset.1 hP') hne).2 hfP

/-- **The union correspondence is isotropic.** Let `|λ| = |μ| + |ν|`, and let `h_a` be the
horizontal weight of the coordinate `z_a`. The form `Σ h_a sympT(e_a, e_b) z_a dz_b` vanishes on
the zero set of every minimal prime of `unionIdeal μ ν λ`. -/
theorem isNullOn_unionIdeal (hs : lam.size = μ.size + ν.size)
    {P : Ideal (MvPolynomial (TVar μ ν lam) ℂ)} (hP : P ∈ (unionIdeal μ ν lam).minimalPrimes) :
    IsNullOn (fun a b => ((wT μ ν lam a TBasis.e1 : ℤ) : ℂ) * chartForm μ ν lam a b) P := by
  classical
  intro v hv
  refine mem_of_forall_mem hP fun p hp hpP => ?_
  have hder : ∀ (u : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ),
      (∀ f ∈ unionIdeal μ ν lam, mkDerivation ℂ u f ∈ P) →
        (fun i => eval p (u i)) ∈ tanAt (unionIdeal μ ν lam) p := by
    intro u hu
    rw [mem_tanAt]
    intro f hf
    have h1 := hpP _ (hu f hf)
    rwa [mkDerivation_eq_sum, map_sum, Finset.sum_congr rfl fun i _ => map_mul (eval p) _ _,
      ← derivAt_apply] at h1
  have h1 := SmoothLag.sympT_eq_zero_of_mem_unionSet hs hp
    (hder _ fun f hf => hP.le (mkDerivation_mem_of_isHomogeneousIdeal (wT μ ν lam) TBasis.e1
      (LinCone.unionIdeal_homogeneous μ ν lam) hf))
    (hder v fun f hf => hv f (hP.le hf))
  rw [← h1, sympT_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul, eval_C, eval_X]
  ring

/-- **The tangent cone of the union correspondence is isotropic.** If `|λ| = |μ| + |ν|`, then the
form `sympT = ω_μ + ω_ν - ω_λ` vanishes on every component of the tangent cone of `𝔏` at the fixed
point of the triple. -/
theorem isNullOn_of_mem_minimalPrimes_tangentConeIdeal (hs : lam.size = μ.size + ν.size)
    {Q : Ideal (MvPolynomial (TVar μ ν lam) ℂ)}
    (hQ : Q ∈ (tangentConeIdeal (unionIdeal μ ν lam)).minimalPrimes) :
    IsNullOn (chartForm μ ν lam) Q := by
  have hspan : initSpan (fun _ => 1) (unionIdeal μ ν lam) =
      tangentConeIdeal (unionIdeal μ ν lam) := by
    rw [initSpan, tangentConeIdeal]
    exact congrArg _ (Set.image_congr fun f _ => StairTC.initForm_one_eq_lowForm f)
  rw [← hspan] at hQ
  obtain ⟨h1, h2⟩ := isNullOn_of_mem_minimalPrimes_initSpan (fun _ => 1)
    (fun P hP => isNullOn_unionIdeal hs hP) (N := 2) (fun _ _ _ => rfl) hQ
  simp only [Nat.cast_one, mul_one] at h2
  have h3 := h1.sub_transpose h2
  refine (congrArg (IsNullOn · Q) ?_).mp h3
  funext a b
  by_cases h0 : chartForm μ ν lam a b = 0
  · rw [chartForm_antisymm b a, h0]
    ring
  · have h4 : ((wT μ ν lam a TBasis.e1 : ℤ) : ℂ) + ((wT μ ν lam b TBasis.e1 : ℤ) : ℂ) = 1 := by
      exact_mod_cast horizontal_add_of_chartForm_ne_zero h0
    rw [chartForm_antisymm b a]
    linear_combination chartForm μ ν lam a b * h4

end

end UnionCorr.Lagrangian
