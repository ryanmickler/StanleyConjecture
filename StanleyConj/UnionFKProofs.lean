import StanleyConj.UnionFK
import StanleyConj.MacSkewDuality
import StanleyConj.MacNormFormula

/-!
# The equivalences of Statement F_K (`union_correspondence_note.tex`, Prop. C.2)

Proofs of the statements of `UnionFK.lean`. The sources are those of `UnionFK.lean`:
`union_correspondence_note.tex` (version of 7–8 December 2026), Appendix C, Proposition C.2, and
I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.19), p. 339,
and (8.7), p. 353.

* `eulerK_eq`: `E_λ = (-1)^{|λ|} q^{-n(λ')-|λ|} t^{-n(λ)} j_λ` (note (C.1)), with
  `j_λ = macNorm macQ macT λ`.
* `macMono_eq`: the monomial of Claim K is `q^{n(μ')+n(ν')} t^{n(λ)+N}`.
* `union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points_holds`: (i) ⇔ (ii).
* `union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds`:
  (i) ⇔ (iii), given `TangentSpaceKNonzero` and `macdonald1995_vi_eq_6_19_norm_formula`.
* `unionMacAllIff`: (iii) ⇔ `UnionMac` and `G_T = 0` off `𝔏`, given `TangentSpaceKNonzero`.
* `tangentSpaceKNonzero_of_kPoly`: the `K`-polynomial of `V_T` (`TangentSpaceKPoly`) gives
  `TangentSpaceKNonzero`.

The proofs follow `UnionGrojnowskiProofs.lean`. The expansion in the basis `J_κ` and the
orthogonality of the `J_κ` are those of `MacSkewDuality.lean` (`eq_sum_macJ_of_isHomogeneous`,
`macForm_macJ_eq_repr`, `macJ_orthogonal`), and `⟨J_κ, J_κ⟩ = j_κ` follows from `macdonald1995_vi_eq_6_19_norm_formula`
(`macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula`).
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-- `E_λ = (-1)^{|λ|} q^{-n(λ')-|λ|} t^{-n(λ)} j_λ` (`union_correspondence_note.tex` (C.1)), where
`E_λ` is `eulerK λ`, `n(λ') = Σ arm` (`armSum`), `n(λ) = Σ leg` (`legSum`) and
`j_λ = macNorm macQ macT λ`. -/
theorem eulerK_eq (lam : YoungDiagram) :
    eulerK lam = (-1) ^ lam.size * (macQ ^ (armSum lam + lam.size))⁻¹ * (macT ^ legSum lam)⁻¹ *
      macNorm macQ macT lam := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  have hbox : ∀ c ∈ lam.cells,
      (1 - (macQ ^ (lam.arm c + 1) * macT ^ lam.leg c)⁻¹) * macLower macQ macT lam c =
        (-1) * ((macQ ^ (lam.arm c + 1))⁻¹ * (macT ^ lam.leg c)⁻¹ *
          (macUpper macQ macT lam c * macLower macQ macT lam c)) := by
    intro c _
    unfold macUpper
    field_simp
    ring
  unfold eulerK macNorm
  rw [Finset.prod_congr rfl hbox, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  unfold armSum legSum YoungDiagram.size
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  ring

/-- The monomial of Claim K, `∏_{b∈μ} q^{arm b} ∏_{b∈ν} q^{arm b} ∏_{b∈λ} t^{leg b + 1}`
(`macMono`), is `q^{n(μ')+n(ν')} t^{n(λ)+|λ|}`. -/
theorem macMono_eq (μ ν lam : YoungDiagram) :
    macMono macQ macT μ ν lam = macQ ^ (armSum μ + armSum ν) * macT ^ (legSum lam + lam.size) := by
  unfold macMono armSum legSum YoungDiagram.size
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

namespace FKProofs

/-! ## Nonvanishing and the normalizations -/

/-- The factor `E_λ = ∏_{b∈λ} (1 - q^{-(a+1)} t^{-l})(1 - q^a t^{l+1})` (`eulerK`) is nonzero in
`ℚ(q,t)`. -/
theorem eulerK_ne_zero (lam : YoungDiagram) : eulerK lam ≠ 0 := by
  rw [eulerK_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (inv_ne_zero (pow_ne_zero _ macQ_ne_zero))) (inv_ne_zero (pow_ne_zero _ macT_ne_zero)))
    (MacCongruence.macNorm_ne_zero lam)

/-- The normalization `n_λ = (-1)^{|λ|} q^{-n(λ')} t^{-|λ|}` (`normK`) is nonzero in `ℚ(q,t)`. -/
theorem normK_ne_zero (lam : YoungDiagram) : normK lam ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (inv_ne_zero (pow_ne_zero _ macQ_ne_zero))) (inv_ne_zero (pow_ne_zero _ macT_ne_zero))

/-- `n_λ = n_μ n_ν q^{n(μ')+n(ν')-n(λ')}` when `|λ| = |μ| + |ν|`. -/
theorem normK_eq_mul {μ ν lam : YoungDiagram} (h : lam.size = μ.size + ν.size) :
    normK lam = normK μ * normK ν * (macQ ^ (armSum μ + armSum ν) / macQ ^ armSum lam) := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  unfold normK
  rw [h, pow_add, pow_add, pow_add]
  field_simp

/-- `K^∨_T = 0` unless `|λ| = |μ| + |ν|`. -/
theorem corrRestrK_of_ne {μ ν lam : YoungDiagram} (h : lam.size ≠ μ.size + ν.size) :
    corrRestrK μ ν lam = 0 :=
  if_neg h

/-- The geometric coefficient at the triple of monomial ideals indexed by `μ, ν, λ`.
For `N = |λ| = |μ| + |ν|`, take the tangent-cone restriction `K^∨_T` of the
union correspondence, divide by the output fixed-point Euler factor `E_λ`, and
multiply by `q^{n(μ')+n(ν')-n(λ')} (t/q)^N`. In other degrees it vanishes.
Form (ii) of Statement F_K asserts that this is the coefficient of `J_λ` in
the ordinary integral Macdonald product `J_μ J_ν`. -/
def coefK (μ ν lam : YoungDiagram) : QQt :=
  macQ ^ (armSum μ + armSum ν) / macQ ^ armSum lam * (macT / macQ) ^ lam.size *
    corrRestrK μ ν lam / eulerK lam

/-- If form (ii) of Statement F_K holds, then for every Macdonald family and all `μ`, `ν`,
`J_μ J_ν = Σ_λ coefK μ ν λ · J_λ`, with `coefK μ ν λ = q^{n(μ')+n(ν')-n(λ')} (t/q)^N K^∨_T / E_λ`. -/
theorem basis_coefK (hB : union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points)
    (P : YoungDiagram → SymFun QQt)
    (hP : IsMacdonaldP macQ macT P) (μ ν : YoungDiagram) :
    macJ macQ macT P μ * macJ macQ macT P ν =
      ∑ᶠ lam, coefK μ ν lam • macJ macQ macT P lam :=
  hB P hP μ ν

/-! ## Finite sums -/

/-- The sum of form (ii) over any finite set containing the partitions of size `|μ| + |ν|`. -/
theorem finsum_coefK_eq_sum (P : YoungDiagram → SymFun QQt) (μ ν : YoungDiagram)
    (T : Finset YoungDiagram) (hT : ∀ lam : YoungDiagram, lam.size = μ.size + ν.size → lam ∈ T) :
    ∑ᶠ lam, coefK μ ν lam • macJ macQ macT P lam =
      ∑ lam ∈ T, coefK μ ν lam • macJ macQ macT P lam := by
  apply finsum_eq_sum_of_support_subset
  intro lam hlam
  by_contra h
  apply hlam
  have hne : lam.size ≠ μ.size + ν.size := fun e => h (Finset.mem_coe.2 (hT lam e))
  simp only [coefK, corrRestrK_of_ne hne, mul_zero, zero_div, zero_smul]

/-- `ι(a)` as a sum over a finite set containing the support of `a`. -/
theorem toSymK_eq_sum (P : YoungDiagram → SymFun QQt) (a : YoungDiagram → QQt)
    (S : Finset YoungDiagram) (hS : ∀ lam, a lam ≠ 0 → lam ∈ S) :
    toSymK P a = ∑ lam ∈ S, (a lam / eulerK lam * normK lam) • macJ macQ macT P lam := by
  unfold toSymK
  apply finsum_eq_sum_of_support_subset
  intro lam hlam
  by_contra h
  apply hlam
  have h0 : a lam = 0 := by
    by_contra h'
    exact h (Finset.mem_coe.2 (hS lam h'))
  simp only [h0, zero_div, zero_mul, zero_smul]

/-- `(a ⋆ b)(λ)` as a double sum over finite sets containing the supports of `a` and `b`. -/
theorem corrProdK_eq_sum (a b : YoungDiagram → QQt) (S₁ S₂ : Finset YoungDiagram)
    (h1 : ∀ μ, a μ ≠ 0 → μ ∈ S₁) (h2 : ∀ ν, b ν ≠ 0 → ν ∈ S₂) (lam : YoungDiagram) :
    corrProdK a b lam =
      ∑ μ ∈ S₁, ∑ ν ∈ S₂,
        (macT / macQ) ^ lam.size * corrRestrK μ ν lam * a μ * b ν / (eulerK μ * eulerK ν) := by
  unfold corrProdK
  rw [finsum_eq_sum_of_support_subset (s := S₁)]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    apply finsum_eq_sum_of_support_subset
    intro ν hν
    by_contra h
    apply hν
    have h0 : b ν = 0 := by
      by_contra h'
      exact h (Finset.mem_coe.2 (h2 ν h'))
    simp only [h0, mul_zero, zero_div]
  · intro μ hμ
    by_contra h
    apply hμ
    have h0 : a μ = 0 := by
      by_contra h'
      exact h (Finset.mem_coe.2 (h1 μ h'))
    simp only [h0, mul_zero, zero_mul, zero_div, finsum_zero]

/-! ## The classes of the fixed points -/

/-- The function `δ_μ` (`fixedClassK μ`, the value `E_μ` at `μ` and `0` elsewhere) has finite
support. -/
theorem fixedClassK_finite (μ : YoungDiagram) : (Function.support (fixedClassK μ)).Finite := by
  classical
  unfold fixedClassK
  exact (Set.finite_singleton μ).subset Pi.support_single_subset

/-- For every family `P`, the map `ι = toSymK P` sends the class `δ_μ` of the fixed point `I_μ` to
`n_μ J_μ`, with `n_μ = normK μ` and `J_μ` the integral form `macJ` of `P`. -/
theorem toSymK_fixedClassK (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) :
    toSymK P (fixedClassK μ) = normK μ • macJ macQ macT P μ := by
  classical
  unfold toSymK
  rw [finsum_eq_single _ μ]
  · simp only [fixedClassK, Pi.single_eq_same]
    rw [div_self (eulerK_ne_zero μ), one_mul]
  · intro x hx
    simp [fixedClassK, Pi.single_eq_of_ne hx]

/-- `(δ_μ ⋆ δ_ν)(λ) = (t/q)^N K^∨_T`. -/
theorem corrProdK_fixedClassK (μ ν lam : YoungDiagram) :
    corrProdK (fixedClassK μ) (fixedClassK ν) lam = (macT / macQ) ^ lam.size * corrRestrK μ ν lam := by
  classical
  unfold corrProdK
  rw [finsum_eq_single _ μ]
  · rw [finsum_eq_single _ ν]
    · simp only [fixedClassK, Pi.single_eq_same]
      rw [mul_assoc _ (eulerK μ), mul_div_assoc,
        div_self (mul_ne_zero (eulerK_ne_zero μ) (eulerK_ne_zero ν)), mul_one]
    · intro x hx
      simp [fixedClassK, Pi.single_eq_of_ne hx]
  · intro x hx
    simp [fixedClassK, Pi.single_eq_of_ne hx]

/-! ## Statement F_K and form (ii) -/

/-- Statement F_K applied to `δ_μ` and `δ_ν` gives form (ii). -/
theorem union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points_of_union_correspondence_k_product_eq_macdonald_j_product
    (hF : union_correspondence_k_product_eq_macdonald_j_product) :
    union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points := by
  intro P hP μ ν
  have h := hF P hP (fixedClassK μ) (fixedClassK ν) (fixedClassK_finite μ) (fixedClassK_finite ν)
  rw [toSymK_fixedClassK, toSymK_fixedClassK, smul_mul_smul_comm] at h
  have hn : normK μ * normK ν ≠ 0 := mul_ne_zero (normK_ne_zero μ) (normK_ne_zero ν)
  show _ = ∑ᶠ lam, coefK μ ν lam • macJ macQ macT P lam
  calc macJ macQ macT P μ * macJ macQ macT P ν
      = (normK μ * normK ν)⁻¹ •
          ((normK μ * normK ν) • (macJ macQ macT P μ * macJ macQ macT P ν)) := by
        rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = (normK μ * normK ν)⁻¹ • toSymK P (corrProdK (fixedClassK μ) (fixedClassK ν)) := by
        rw [h]
    _ = ∑ᶠ lam, coefK μ ν lam • macJ macQ macT P lam := by
        unfold toSymK
        rw [smul_finsum]
        refine finsum_congr fun lam => ?_
        rw [corrProdK_fixedClassK, smul_smul]
        congr 1
        by_cases hs : lam.size = μ.size + ν.size
        · rw [normK_eq_mul hs, coefK, show ∀ n A R : QQt, n⁻¹ * (A * (n * R)) = (n⁻¹ * n) * (A * R)
            from fun n A R => by ring, inv_mul_cancel₀ hn, one_mul]
          ring
        · rw [coefK, corrRestrK_of_ne hs]
          simp

/-- Form (ii) gives Statement F_K, by bilinearity. -/
theorem union_correspondence_k_product_eq_macdonald_j_product_of_on_fixed_points
    (hB : union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points) :
    union_correspondence_k_product_eq_macdonald_j_product := by
  intro P hP a b ha hb
  have h1 : ∀ μ, a μ ≠ 0 → μ ∈ ha.toFinset := fun μ h => ha.mem_toFinset.2 h
  have h2 : ∀ ν, b ν ≠ 0 → ν ∈ hb.toFinset := fun ν h => hb.mem_toFinset.2 h
  have hT : ∀ μ ∈ ha.toFinset, ∀ ν ∈ hb.toFinset, ∀ lam : YoungDiagram,
      lam.size = μ.size + ν.size →
        lam ∈ MacCongruence.sizeLE
          (ha.toFinset.sup YoungDiagram.size + hb.toFinset.sup YoungDiagram.size) := by
    intro μ hμ ν hν lam hlam
    rw [MacCongruence.mem_sizeLE, hlam]
    exact Nat.add_le_add (Finset.le_sup (f := YoungDiagram.size) hμ)
      (Finset.le_sup (f := YoungDiagram.size) hν)
  have hsupp : ∀ lam, corrProdK a b lam ≠ 0 → lam ∈ MacCongruence.sizeLE
      (ha.toFinset.sup YoungDiagram.size + hb.toFinset.sup YoungDiagram.size) := by
    intro lam hne
    by_contra hlam
    apply hne
    rw [corrProdK_eq_sum a b _ _ h1 h2]
    refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν hν => ?_
    rw [corrRestrK_of_ne (fun h => hlam (hT μ hμ ν hν lam h)), mul_zero, zero_mul, zero_mul,
      zero_div]
  rw [toSymK_eq_sum P _ _ hsupp, toSymK_eq_sum P a _ h1, toSymK_eq_sum P b _ h2,
    Finset.sum_mul_sum]
  have hR : ∀ μ ∈ ha.toFinset, ∀ ν ∈ hb.toFinset,
      (a μ / eulerK μ * normK μ) • macJ macQ macT P μ *
          (b ν / eulerK ν * normK ν) • macJ macQ macT P ν =
        ∑ lam ∈ MacCongruence.sizeLE
            (ha.toFinset.sup YoungDiagram.size + hb.toFinset.sup YoungDiagram.size),
          (a μ / eulerK μ * normK μ * (b ν / eulerK ν * normK ν) * coefK μ ν lam) •
            macJ macQ macT P lam := by
    intro μ hμ ν hν
    rw [smul_mul_smul_comm, basis_coefK hB P hP μ ν, finsum_coefK_eq_sum P μ ν _ (hT μ hμ ν hν),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [smul_smul]
  have hL : ∀ lam ∈ MacCongruence.sizeLE
      (ha.toFinset.sup YoungDiagram.size + hb.toFinset.sup YoungDiagram.size),
      (corrProdK a b lam / eulerK lam * normK lam) • macJ macQ macT P lam =
        ∑ μ ∈ ha.toFinset, ∑ ν ∈ hb.toFinset,
          (a μ / eulerK μ * normK μ * (b ν / eulerK ν * normK ν) * coefK μ ν lam) •
            macJ macQ macT P lam := by
    intro lam _
    rw [corrProdK_eq_sum a b _ _ h1 h2, Finset.sum_div, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    by_cases hs : lam.size = μ.size + ν.size
    · rw [normK_eq_mul hs, coefK]
      ring
    · rw [coefK, corrRestrK_of_ne hs]
      ring
  rw [Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun ν hν => hR μ hμ ν hν,
    Finset.sum_congr rfl hL]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ => Finset.sum_comm)

/-! ## Form (ii) and Claim K at every triple -/

/-- The field identity behind `coefK_mul`, with `s = (-1)^N`. -/
theorem coef_algebra {F : Type*} [Field F] {q t S N K s : F} {a c L l : ℕ} (hq : q ≠ 0)
    (hS : S ≠ 0) (hN : N ≠ 0) (hs : s * s = 1) :
    q ^ a / q ^ c * (t / q) ^ L * (K / S) / (s * (q ^ (c + L))⁻¹ * (t ^ l)⁻¹ * N) * N * S =
      s * (q ^ a * t ^ (l + L)) * K := by
  have h1 : (q ^ c)⁻¹ * q ^ c = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq)
  have h2 : (q ^ L)⁻¹ * q ^ L = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq)
  have h3 : S⁻¹ * S = 1 := inv_mul_cancel₀ hS
  have h4 : N⁻¹ * N = 1 := inv_mul_cancel₀ hN
  have h5 : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  rw [div_eq_mul_inv _ (s * (q ^ (c + L))⁻¹ * (t ^ l)⁻¹ * N)]
  simp only [mul_inv, inv_inv]
  calc _ = s⁻¹ * (q ^ a * t ^ (l + L)) * K * ((q ^ c)⁻¹ * q ^ c) * ((q ^ L)⁻¹ * q ^ L) *
        (S⁻¹ * S) * (N⁻¹ * N) := by ring
    _ = _ := by rw [h1, h2, h3, h4, h5]; ring

/-- The coefficient of form (ii) times `j_λ 𝒦(V_T)` is the right side of Claim K. -/
theorem coefK_mul {μ ν lam : YoungDiagram} (hsize : lam.size = μ.size + ν.size)
    (hTS : kEval macQ macT⁻¹ (kTS μ ν lam) ≠ 0) :
    coefK μ ν lam * macNorm macQ macT lam * kEval macQ macT⁻¹ (kTS μ ν lam) =
      (-1) ^ lam.size * macMono macQ macT μ ν lam * kEval macQ macT⁻¹ (kTC μ ν lam) := by
  have hs : ((-1 : QQt) ^ lam.size) * (-1) ^ lam.size = 1 := by
    rw [← mul_pow]
    norm_num
  rw [coefK, corrRestrK, if_pos hsize, eulerK_eq, macMono_eq]
  exact coef_algebra macQ_ne_zero hTS (MacCongruence.macNorm_ne_zero lam) hs

/-- Form (ii) and the norm formula give `G_T = c_T j_λ`, with `c_T` the coefficient of `J_λ`. -/
theorem macPair_of_basis
    (hB : union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points)
    (hN : macdonald1995_vi_eq_6_19_norm_formula) (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P)
    {μ ν lam : YoungDiagram}
    (hsize : lam.size = μ.size + ν.size) :
    macPair macQ macT P μ ν lam = coefK μ ν lam * macNorm macQ macT lam := by
  unfold macPair
  rw [basis_coefK hB P hP μ ν, finsum_coefK_eq_sum P μ ν (MacCongruence.sizeEq (μ.size + ν.size))
    (fun κ h => MacCongruence.mem_sizeEq.2 h), MacCongruence.macForm_sum_smul_left',
    Finset.sum_eq_single lam]
  · rw [MacCongruence.macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula hN hP]
  · intro κ _ hκ
    rw [MacCongruence.macJ_orthogonal hP hκ, mul_zero]
  · intro h
    exact absurd (MacCongruence.mem_sizeEq.2 hsize) h

/-- Claim K at every triple gives form (ii), by the expansion of `J_μ J_ν` in the basis `J_κ`. -/
theorem basis_of_unionMacAll (hTS : TangentSpaceKNonzero) (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (hU : UnionMacAll) :
    union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points := by
  intro P hP μ ν
  have hμ : SymFun.IsHomogeneous (macJ macQ macT P μ) μ.size :=
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) μ.size).smul_mem _
      (IsOrthoTriangular.homogeneous hP μ)
  have hν : SymFun.IsHomogeneous (macJ macQ macT P ν) ν.size :=
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) ν.size).smul_mem _
      (IsOrthoTriangular.homogeneous hP ν)
  have hhom : SymFun.IsHomogeneous (macJ macQ macT P μ * macJ macQ macT P ν)
      (μ.size + ν.size) :=
    IsWeightedHomogeneous.mul hμ hν
  show _ = ∑ᶠ lam, coefK μ ν lam • macJ macQ macT P lam
  rw [finsum_coefK_eq_sum P μ ν (MacCongruence.sizeEq (μ.size + ν.size))
    (fun κ h => MacCongruence.mem_sizeEq.2 h)]
  refine (MacCongruence.eq_sum_macJ_of_isHomogeneous hP hhom _
    (fun τ => MacCongruence.mem_sizeEq)).trans (Finset.sum_congr rfl fun lam hlam => ?_)
  congr 1
  have hsize := MacCongruence.mem_sizeEq.1 hlam
  have hT := hTS μ ν lam hsize
  have hNl := MacCongruence.macNorm_ne_zero lam
  have h1 := MacCongruence.macForm_macJ_eq_repr hP lam (macJ macQ macT P μ * macJ macQ macT P ν)
  rw [MacCongruence.macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula hN hP] at h1
  have h2 := hU P hP μ ν lam hsize
  have hpair : macPair macQ macT P μ ν lam =
      macForm macQ macT (macJ macQ macT P lam) (macJ macQ macT P μ * macJ macQ macT P ν) :=
    diagForm_comm _ _ _
  rw [hpair, h1, ← coefK_mul hsize hT] at h2
  exact mul_right_cancel₀ hNl (mul_right_cancel₀ hT h2)

/-! ## The tangent cone off `𝔏` -/

/-- If `constantCoeff f ≠ 0`, the form of lowest degree of `f` is its constant term. -/
theorem lowForm_of_constantCoeff_ne_zero {σ : Type*} {f : MvPolynomial σ ℂ}
    (h : constantCoeff f ≠ 0) : lowForm f = C (constantCoeff f) := by
  have hmem : (0 : σ →₀ ℕ) ∈ f.support := by
    rw [mem_support_iff, ← constantCoeff_eq]
    exact h
  have hd : lowDeg f = 0 := by
    unfold lowDeg
    rw [dif_pos ⟨0, hmem⟩]
    apply Nat.eq_zero_of_le_zero
    apply Finset.min'_le
    exact Finset.mem_image.2 ⟨0, hmem, map_zero Finsupp.degree⟩
  unfold lowForm
  rw [hd, homogeneousComponent_zero, constantCoeff_eq]

/-- Away from the union some equation has nonzero value at the monomial
point. Its lowest form is a unit in the polynomial ring, and the equation
itself is a unit in the ambient local ring. These give the cone and derived
fibre vanishing arguments, respectively. -/
theorem exists_unionEquation_of_not_onUnion {μ ν lam : YoungDiagram}
    (h : ¬ OnUnion μ ν lam) : ∃ f ∈ unionIdeal μ ν lam, constantCoeff f ≠ 0 := by
  unfold OnUnion at h
  push Not at h
  exact h

/-- Off the union the tangent cone is empty since its ideal contains a
nonzero constant. No size constraint on the triple is required. -/
theorem tangentConeIdeal_eq_top_of_not_onUnion {μ ν lam : YoungDiagram}
    (h : ¬ OnUnion μ ν lam) : tangentConeIdeal (unionIdeal μ ν lam) = ⊤ := by
  obtain ⟨f, hf, hc⟩ := exists_unionEquation_of_not_onUnion h
  have hmem : lowForm f ∈ tangentConeIdeal (unionIdeal μ ν lam) :=
    Ideal.subset_span (Set.mem_image_of_mem lowForm hf)
  apply Ideal.eq_top_of_isUnit_mem _ hmem
  rw [lowForm_of_constantCoeff_ne_zero hc]
  exact (Ne.isUnit hc).map C

/-- If `I_T ∉ 𝔏`, then `𝒦(TC_T)` in the chart space is `0` at `u = q`, `v = 1/t`: the tangent
cone ideal is the whole ring. -/
theorem kEval_kTC_of_not_onUnion {μ ν lam : YoungDiagram} (h : ¬ OnUnion μ ν lam) :
    kEval macQ macT⁻¹ (kTC μ ν lam) = 0 := by
  unfold kTC
  rw [tangentConeIdeal_eq_top_of_not_onUnion h, Window.kPoly_top]
  simp [kEval]

end FKProofs

open FKProofs

/-- Statement F_K is equivalent to its form (ii) on the classes of the fixed points
(`union_correspondence_note.tex`, Prop. C.2, (i) ⇔ (ii)). -/
theorem union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points_holds :
    union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points :=
  ⟨union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points_of_union_correspondence_k_product_eq_macdonald_j_product,
    union_correspondence_k_product_eq_macdonald_j_product_of_on_fixed_points⟩

/-- Given `TangentSpaceKNonzero` and Macdonald's norm formula, Statement F_K is equivalent to
Claim K at every triple with `|λ| = |μ| + |ν|` (`UnionMacAll`; `union_correspondence_note.tex`,
Prop. C.2, (i) ⇔ (iii)). -/
theorem union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds :
    union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple := by
  intro hTS hN
  refine union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points_holds.trans
    ⟨fun hB => ?_, basis_of_unionMacAll hTS hN⟩
  intro Q hQ μ ν lam hsize
  rw [macPair_of_basis hB hN Q hQ hsize]
  exact coefK_mul hsize (hTS μ ν lam hsize)

/-- Given `TangentSpaceKNonzero`, Claim K at every triple (`UnionMacAll`) holds if and only if
Claim K holds at the triples with `I_T ∈ 𝔏` (`UnionMac`) and `G_T = 0` at the triples with
`|λ| = |μ| + |ν|` and `I_T ∉ 𝔏` (`OffUnionVanish`). -/
theorem unionMacAllIff : UnionMacAllIff := by
  intro hTS
  constructor
  · intro hU
    refine ⟨fun Q hQ μ ν lam hsize _ => hU Q hQ μ ν lam hsize, fun Q hQ μ ν lam hsize hoff => ?_⟩
    have h := hU Q hQ μ ν lam hsize
    rw [kEval_kTC_of_not_onUnion hoff, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (hTS μ ν lam hsize)
  · rintro ⟨hM, hV⟩ Q hQ μ ν lam hsize
    by_cases hon : OnUnion μ ν lam
    · exact hM Q hQ μ ν lam hsize hon
    · rw [hV Q hQ μ ν lam hsize hon, kEval_kTC_of_not_onUnion hon, zero_mul, mul_zero]

/-- The `K`-polynomial formula for `V_T` (`TangentSpaceKPoly`) implies that `𝒦(V_T) ≠ 0` at
`u = q`, `v = 1/t` for every triple with `|λ| = |μ| + |ν|` (`TangentSpaceKNonzero`). -/
theorem tangentSpaceKNonzero_of_kPoly (h : TangentSpaceKPoly) : TangentSpaceKNonzero := by
  intro μ ν lam _
  have hq : macQ ≠ 0 := macQ_ne_zero
  have ht : macT⁻¹ ≠ 0 := inv_ne_zero macT_ne_zero
  have h2 := congrArg (kEval macQ macT⁻¹) (h μ ν lam)
  rw [StairTC.kEval_altSumM _ _ hq ht _ _ (kTS_finite _ _ _),
    StairTC.kEval_altSumM _ _ hq ht _ _ StairTC.delta0_support_finite, StairTC.kEval_delta0,
    mul_one] at h2
  intro h0
  rw [h0, mul_zero, eq_comm] at h2
  refine Multiset.prod_ne_zero (fun hz => ?_) h2
  obtain ⟨v, hv, hv0⟩ := Multiset.mem_map.mp hz
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
  apply macQ_zpow_mul_ne_one (wT _ _ _ x TBasis.e1) (wT _ _ _ x TBasis.e2)
  · by_contra hc
    push Not at hc
    apply wT_ne_zero _ _ _ x
    ext b
    rcases b
    · exact hc.1
    · exact hc.2
    · exact wT_deg _ _ _ x
  · have h0' : 1 - macQ ^ (wT _ _ _ x TBasis.e1) * macT⁻¹ ^ (wT _ _ _ x TBasis.e2) = 0 := by
      simpa [wT'] using hv0
    exact (sub_eq_zero.mp h0').symm

/-- **Statement F_K is Claim K** (`union_correspondence_note.tex`, Prop. C.2): given the
`K`-polynomial formula for `V_T` (`TangentSpaceKPoly`) and Macdonald's norm formula, the
`K`-theoretic Statement F holds if and only if Conjecture 2 (`UnionMac`, Claim K at the triples
with `I_T ∈ 𝔏`) holds and `G_T = 0` at the other triples with `|λ| = |μ| + |ν|`. The form without
the first hypothesis is
`union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish_of_mac_norm_formula`
(`TangentSpaceProof.lean`). -/
theorem union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish_of_tangent_space_k_poly_and_mac_norm_formula
    (hTS : TangentSpaceKPoly) (hN : macdonald1995_vi_eq_6_19_norm_formula) :
    union_correspondence_k_product_eq_macdonald_j_product ↔ UnionMac ∧ OffUnionVanish := by
  have hT := tangentSpaceKNonzero_of_kPoly hTS
  exact (union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds
    hT hN).trans (unionMacAllIff hT)

end

end UnionCorr
