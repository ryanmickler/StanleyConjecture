import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Algebra
import StanleyConj.MacdonaldUnique

/-!
# The inversion `(q, t) ↦ (q⁻¹, t⁻¹)`: Macdonald VI (4.14)(iv) and (8.5)

Macdonald VI (8.5) states
`J_λ(x; q⁻¹, t⁻¹) = (-1)^{|λ|} q^{-n(λ')} t^{-n(λ)-|λ|} J_λ(x; q, t)`.
Macdonald proves it from VI (4.14)(iv), `P_λ(x; q⁻¹, t⁻¹) = P_λ(x; q, t)`, and from
`c_λ(q⁻¹, t⁻¹) = (-1)^{|λ|} q^{-n(λ')} t^{-n(λ)-|λ|} c_λ(q, t)`. staircase.tex, Lemma 2.5, and
wall_factorization_2.tex, Lemma 2.11, use (8.5) as `J_σ ∘ ι = κ_σ J_σ` with
`κ_σ = (-1)^{|σ|} q^{-n(σ')} t^{-n(σ)-|σ|}` (`SymFun.macKappa`).

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (2.3), p. 309,
  VI (4.14)(iv), p. 324, and VI (8.5), p. 353.
* staircase.tex (file of 5 December 2026), Lemma 2.5, and wall_factorization_2.tex (file of
  7 December 2026), Lemma 2.11. Ours, unpublished: they apply (8.5) in the form above.

Parameter form, over any field `F` with `q, t ≠ 0`, with no hypothesis beyond the definitions:
* `SymFun.macForm_inv`: `⟨f, g⟩_{q⁻¹,t⁻¹} = (t/q)^n ⟨f, g⟩_{q,t}` for `f` homogeneous of degree `n`
  (Macdonald VI (2.3));
* `SymFun.IsMacdonaldP.macdonald1995_vi_eq_4_14_iv_inverse_parameters`: a family satisfying the
  characterization VI (4.7) at `(q, t)` satisfies it at `(q⁻¹, t⁻¹)`;
* `SymFun.macC_inv`, `SymFun.macdonald1995_vi_eq_8_5_integral_form_inverse_parameters`:
  `c_λ(q⁻¹, t⁻¹) = κ_λ c_λ(q, t)`, and so `J_λ` built at `(q⁻¹, t⁻¹)` from the same family is
  `κ_λ J_λ`.

Substitution form, over `ℚ(q,t)`, for a ring endomorphism `ι` with `ι q = q⁻¹` and
`ι t = t⁻¹`, applied to the coefficients:
* `SymFun.macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion`: `ι(P_λ) = P_λ` (Macdonald VI (4.14)(iv));
* `SymFun.macdonald1995_vi_eq_8_5_j_under_inversion`: `ι(J_λ) = κ_λ J_λ` (Macdonald VI (8.5)).
These use the uniqueness `SymFun.macdonald1995_vi_eq_4_7_uniqueness`, as Macdonald's proof does, and no
`sorry`: neither needs the existence of the family.
-/

open MvPolynomial

noncomputable section

namespace YoungDiagram

/-- `n(μ) = Σ_{c ∈ μ} l_μ(c)` (staircase.tex, Definition 2.1). -/
def legSum (μ : YoungDiagram) : ℕ := ∑ c ∈ μ.cells, μ.leg c

/-- The arm of the cell `(i, j)` in `μ` is the leg of the cell `(j, i)` in the transpose `μ'`. -/
theorem arm_eq_leg_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.arm c = μ.transpose.leg c.swap := by
  simp [arm, leg, colLen_transpose]

/-- `Σ_{c ∈ μ} a_μ(c) = n(μ')`. -/
theorem sum_arm_eq_legSum_transpose (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.arm c = μ.transpose.legSum := by
  unfold legSum
  show _ = ∑ c ∈ (Equiv.prodComm ℕ ℕ).finsetCongr μ.cells, μ.transpose.leg c
  rw [Equiv.finsetCongr_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [arm_eq_leg_transpose]
  rfl

end YoungDiagram

namespace SymFun

variable {F : Type*} [Field F]

/-- `κ_λ(q,t) = (-1)^{|λ|} q^{-n(λ')} t^{-n(λ)-|λ|}`. -/
def macKappa (q t : F) (lam : YoungDiagram) : F :=
  (-1) ^ lam.size * (q ^ lam.transpose.legSum)⁻¹ * (t ^ (lam.legSum + lam.size))⁻¹

theorem macWeight_inv {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (ρ : PowType) :
    macWeight q⁻¹ t⁻¹ ρ = (t / q) ^ ρ.size * macWeight q t ρ := by
  have key : ∀ k : ℕ,
      (1 - q⁻¹ ^ k) / (1 - t⁻¹ ^ k) = (t / q) ^ k * ((1 - q ^ k) / (1 - t ^ k)) := by
    intro k
    have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq
    have htk : t ^ k ≠ 0 := pow_ne_zero _ ht
    have e1 : 1 - q⁻¹ ^ k = -(q ^ k)⁻¹ * (1 - q ^ k) := by
      rw [inv_pow]
      field_simp
      ring
    have e2 : 1 - t⁻¹ ^ k = -(t ^ k)⁻¹ * (1 - t ^ k) := by
      rw [inv_pow]
      field_simp
      ring
    rw [e1, e2, mul_div_mul_comm, neg_div_neg_eq, inv_div_inv, div_pow]
  have hpow : (ρ.prod fun k m => ((t / q) ^ (k : ℕ)) ^ m) =
      (t / q) ^ (ρ.sum fun k m => (k : ℕ) * m) := by
    simp only [← pow_mul, Finsupp.prod, Finsupp.sum]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  unfold macWeight PowType.size
  simp only [key, mul_pow, Finsupp.prod_mul]
  rw [hpow]
  ring

/-- **Macdonald VI (2.3)** (p. 309): for `f` homogeneous of degree `n`,
`⟨f, g⟩_{q⁻¹,t⁻¹} = (t/q)^n ⟨f, g⟩_{q,t}`. The book also takes `g` homogeneous of degree `n`. -/
theorem macForm_inv {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) {f : SymFun F} {n : ℕ}
    (hf : IsHomogeneous f n) (g : SymFun F) :
    macForm q⁻¹ t⁻¹ f g = (t / q) ^ n * macForm q t f g := by
  unfold macForm diagForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hdeg : PowType.size ρ = n := by
    have h : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = n := hf (mem_support_iff.1 hρ)
    have e : PowType.size ρ = Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ := by
      simp only [PowType.size, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e, h]
  rw [macWeight_inv hq ht, hdeg]
  ring

/-- **Macdonald VI (4.14)(iv), parameter form** (p. 324). A family satisfying the characterization
VI (4.7) at `(q, t)` satisfies it at `(q⁻¹, t⁻¹)`. The book states `P_λ(x; q⁻¹, t⁻¹) = P_λ(x; q, t)`,
which is this statement by the uniqueness in (4.7). Proof: `macForm_inv`, as in the book. -/
theorem IsMacdonaldP.macdonald1995_vi_eq_4_14_iv_inverse_parameters {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) {P : YoungDiagram → SymFun F}
    (hP : IsMacdonaldP q t P) : IsMacdonaldP q⁻¹ t⁻¹ P := by
  unfold IsMacdonaldP at hP ⊢
  refine ⟨hP.homogeneous, hP.monic, hP.triangular, fun lam μ h => ?_⟩
  rw [macForm_inv hq ht (hP.homogeneous lam), hP.orthogonal lam μ h, mul_zero]

/-- `c_λ(q⁻¹, t⁻¹) = κ_λ c_λ(q, t)`, with `c_λ` the product of the lower hooks of Macdonald VI (8.1).
Proof: `Σ_c a(c) = n(λ')` and `Σ_c l(c) = n(λ)`, as in the text after VI (8.4). -/
theorem macC_inv {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (lam : YoungDiagram) :
    macC q⁻¹ t⁻¹ lam = macKappa q t lam * macC q t lam := by
  have key : ∀ c ∈ lam.cells, macLower q⁻¹ t⁻¹ lam c =
      (-1) * (q ^ lam.arm c)⁻¹ * (t ^ (lam.leg c + 1))⁻¹ * macLower q t lam c := by
    intro c _
    unfold macLower
    have h1 : q ^ lam.arm c ≠ 0 := pow_ne_zero _ hq
    have h2 : t ^ (lam.leg c + 1) ≠ 0 := pow_ne_zero _ ht
    rw [inv_pow, inv_pow]
    field_simp
    ring
  unfold macC macKappa
  rw [Finset.prod_congr rfl key]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [YoungDiagram.sum_arm_eq_legSum_transpose, Finset.sum_add_distrib]
  simp [YoungDiagram.legSum, YoungDiagram.size]

/-- **Macdonald VI (8.5), parameter form** (p. 353). The integral form `c_λ(q⁻¹, t⁻¹) P_λ` built
from the same family `P` is `κ_λ J_λ`. The book states `J_λ(x; q⁻¹, t⁻¹) = κ_λ J_λ(x; q, t)`, where
`P_λ` is the same at `(q⁻¹, t⁻¹)` by VI (4.14)(iv). Proof: `macC_inv`. -/
theorem macdonald1995_vi_eq_8_5_integral_form_inverse_parameters {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (P : YoungDiagram → SymFun F)
    (lam : YoungDiagram) : macJ q⁻¹ t⁻¹ P lam = macKappa q t lam • macJ q t P lam := by
  unfold macJ
  rw [macC_inv hq ht, mul_smul]

section map

variable {F' : Type*} [Field F'] (φ : F →+* F')

/-- Applying a field homomorphism `φ` to the coefficients of a homogeneous symmetric function of
degree `n` gives a homogeneous symmetric function of degree `n`. -/
theorem isHomogeneous_map {f : SymFun F} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (MvPolynomial.map φ f) n := by
  intro d hd
  rw [coeff_map] at hd
  exact hf fun h => hd (by rw [h, map_zero])

/-- The evaluation into `N` variables commutes with applying a field homomorphism `φ` to the
coefficients. -/
theorem toPoly_map (N : ℕ) (f : SymFun F) :
    toPoly N (MvPolynomial.map φ f) = MvPolynomial.map φ (toPoly N f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [toPoly]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p k hp =>
    simp only [map_mul, map_X, hp]
    congr 1
    simp [toPoly, psum, map_sum, map_pow, map_X]

/-- The coefficient of the monomial `x^μ` in `N` variables (`monCoeff`) of `φ(f)` is `φ` of the
coefficient of `f`, for a field homomorphism `φ` applied to the coefficients. -/
theorem monCoeff_map (N : ℕ) (μ : YoungDiagram) (f : SymFun F) :
    monCoeff N μ (MvPolynomial.map φ f) = φ (monCoeff N μ f) := by
  unfold monCoeff
  rw [toPoly_map, coeff_map]

theorem diagForm_map (w : PowType → F) (f g : SymFun F) :
    diagForm (fun ρ => φ (w ρ)) (MvPolynomial.map φ f) (MvPolynomial.map φ g) =
      φ (diagForm w f g) := by
  unfold diagForm
  rw [support_map_of_injective _ φ.injective, map_sum]
  simp [coeff_map, map_mul]

theorem macWeight_map (q t : F) (ρ : PowType) :
    macWeight (φ q) (φ t) ρ = φ (macWeight q t ρ) := by
  simp [macWeight, map_finsuppProd, map_div₀, map_pow, map_sub, map_one, map_natCast]

/-- For a field homomorphism `φ` applied to the coefficients,
`⟨φ(f), φ(g)⟩_{φ q, φ t} = φ(⟨f, g⟩_{q,t})` for the Macdonald scalar product of VI (1.5). -/
theorem macForm_map (q t : F) (f g : SymFun F) :
    macForm (φ q) (φ t) (MvPolynomial.map φ f) (MvPolynomial.map φ g) = φ (macForm q t f g) := by
  unfold macForm
  rw [show macWeight (φ q) (φ t) = fun ρ => φ (macWeight q t ρ) from
    funext (macWeight_map φ q t)]
  exact diagForm_map φ _ f g

theorem macC_map (q t : F) (lam : YoungDiagram) :
    macC (φ q) (φ t) lam = φ (macC q t lam) := by
  simp [macC, macLower, map_prod]

/-- A field homomorphism `φ` sends a family satisfying VI (4.7) at `(q, t)` to a family
satisfying it at `(φ q, φ t)`. -/
theorem IsMacdonaldP.map {q t : F} {P : YoungDiagram → SymFun F} (hP : IsMacdonaldP q t P) :
    IsMacdonaldP (φ q) (φ t) (fun lam => MvPolynomial.map φ (P lam)) := by
  unfold IsMacdonaldP at hP ⊢
  refine ⟨fun lam => isHomogeneous_map φ (hP.homogeneous lam), fun lam => ?_,
    fun lam μ hμ h => ?_, fun lam μ h => ?_⟩
  · rw [monCoeff_map, hP.monic, map_one]
  · exact hP.triangular lam μ hμ fun h0 => h (by rw [monCoeff_map, h0, map_zero])
  · rw [macForm_map, hP.orthogonal lam μ h, map_zero]

end map

end SymFun

/-- The variable `q` of `ℚ(q,t)` is nonzero. -/
theorem macQ_ne_zero : macQ ≠ 0 := by
  intro h
  apply MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)
  exact IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt (h.trans (map_zero _).symm)

/-- The variable `t` of `ℚ(q,t)` is nonzero. -/
theorem macT_ne_zero : macT ≠ 0 := by
  intro h
  apply MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 2)
  exact IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt (h.trans (map_zero _).symm)

namespace SymFun

/-- **Macdonald VI (4.14)(iv), substitution form** (p. 324). For a ring endomorphism `ι` of
`ℚ(q,t)` with `ι q = q⁻¹` and `ι t = t⁻¹`, applying `ι` to the coefficients fixes every `P_λ`. This
is the printed `P_λ(x; q⁻¹, t⁻¹) = P_λ(x; q, t)`. Proof: the parameter form and the uniqueness
`macdonald1995_vi_eq_4_7_uniqueness`. -/
theorem macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹) (hιt : ι macT = macT⁻¹)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    MvPolynomial.map ι (P lam) = P lam := by
  have h1 := (hP.macdonald1995_vi_eq_4_14_iv_inverse_parameters macQ_ne_zero macT_ne_zero).map ι
  rw [map_inv₀, map_inv₀, hιq, hιt, inv_inv, inv_inv] at h1
  exact congrFun (macdonald1995_vi_eq_4_7_uniqueness h1 hP) lam

/-- **Macdonald VI (8.5), substitution form** (p. 353), in the form used by staircase.tex,
Lemma 2.5: `J_λ ∘ ι = κ_λ J_λ` with `κ_λ = (-1)^{|λ|} q^{-n(λ')} t^{-n(λ)-|λ|}`. This is the
printed `J_λ(x; q⁻¹, t⁻¹) = κ_λ J_λ(x; q, t)`. Proof: the parameter form of (8.5), with
`macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion` and `macC_map`. -/
theorem macdonald1995_vi_eq_8_5_j_under_inversion (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹) (hιt : ι macT = macT⁻¹)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    MvPolynomial.map ι (macJ macQ macT P lam) = macKappa macQ macT lam • macJ macQ macT P lam := by
  have h : MvPolynomial.map ι (macJ macQ macT P lam) = macJ macQ⁻¹ macT⁻¹ P lam := by
    simp only [macJ, smul_eq_C_mul, map_mul, map_C, macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion ι hιq hιt hP lam]
    rw [← macC_map, hιq, hιt]
  rw [h, macdonald1995_vi_eq_8_5_integral_form_inverse_parameters macQ_ne_zero macT_ne_zero]

end SymFun

/-! ### Existence of the inversion of `ℚ(q,t)` -/

namespace QQt

/-- Evaluation `ℚ[q,t] → ℚ(q,t)` at `(v 0, v 1)`. -/
def ev (v : Fin 2 → QQt) : MvPolynomial (Fin 2) ℚ →+* QQt := eval₂Hom (Rat.castHom QQt) v

theorem ev_monomial (v : Fin 2 → QQt) (s : Fin 2 →₀ ℕ) (a : ℚ) :
    ev v (monomial s a) = (a : QQt) * (v 0 ^ s 0 * v 1 ^ s 1) := by
  rw [ev, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  rfl

theorem algebraMap_eq_ev : algebraMap (MvPolynomial (Fin 2) ℚ) QQt = ev ![macQ, macT] := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [ev, eval₂Hom_C]
    exact (eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ) QQt).comp C) r).trans
      (eq_ratCast (Rat.castHom QQt) r).symm
  · intro i
    fin_cases i <;> simp [ev, macQ, macT]

/-- `p(q⁻¹, t⁻¹) = 0` implies `p = 0`: multiply by `(qt)^D` with `D` the total degree of `p`;
the result is the image of the polynomial with coefficients `p_m` at the exponents `D - m`. -/
theorem ev_inv_injective : Function.Injective (ev ![macQ⁻¹, macT⁻¹]) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  set D := p.totalDegree
  have hle : ∀ m ∈ p.support, ∀ i, m i ≤ D := by
    intro m hm i
    have h1 := le_totalDegree hm
    have h2 : m i ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      fin_cases i <;> simp
    omega
  let rev : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm fun i => D - m i
  have hrev : ∀ m i, rev m i = D - m i := fun _ _ => rfl
  let pt : MvPolynomial (Fin 2) ℚ := ∑ m ∈ p.support, monomial (rev m) (coeff m p)
  have hpt : algebraMap (MvPolynomial (Fin 2) ℚ) QQt pt =
      (macQ * macT) ^ D * ev ![macQ⁻¹, macT⁻¹] p := by
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum, algebraMap_eq_ev]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ev_monomial, ev_monomial, hrev, hrev]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [pow_sub₀ _ macQ_ne_zero (hle m hm 0), pow_sub₀ _ macT_ne_zero (hle m hm 1), inv_pow,
      inv_pow]
    ring
  have hpt0 : pt = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    (by rw [hpt, hp, mul_zero, map_zero])
  ext m
  rw [coeff_zero]
  by_contra hne
  have hm : m ∈ p.support := mem_support_iff.2 hne
  have hcoeff : coeff (rev m) pt = coeff m p := by
    simp only [pt, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' hm' hne'
      rw [if_neg]
      intro heq
      apply hne'
      ext i
      have h := congrArg (fun f => f i) heq
      simp only [hrev] at h
      have := hle m' hm' i
      have := hle m hm i
      omega
    · intro h
      exact absurd hm h
  rw [hpt0, coeff_zero] at hcoeff
  exact hne hcoeff.symm

end QQt

/-- There is a ring endomorphism `ι` of `ℚ(q,t)` with `ι q = q⁻¹` and `ι t = t⁻¹`, so the
hypotheses of `SymFun.macdonald1995_vi_eq_8_5_j_under_inversion` can be met. -/
theorem exists_inversion : ∃ ι : QQt →+* QQt, ι macQ = macQ⁻¹ ∧ ι macT = macT⁻¹ := by
  refine ⟨IsFractionRing.lift QQt.ev_inv_injective, ?_, ?_⟩
  · show IsFractionRing.lift _ (algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 0)) = _
    rw [IsFractionRing.lift_algebraMap]
    simp [QQt.ev]
  · show IsFractionRing.lift _ (algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 1)) = _
    rw [IsFractionRing.lift_algebraMap]
    simp [QQt.ev]
