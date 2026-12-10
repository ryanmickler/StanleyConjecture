import StanleyConj.MacdonaldOperator
import StanleyConj.OperatorExistence
import StanleyConj.CauchyKernel
import StanleyConj.MacdonaldUnique

/-!
# Existence of the Macdonald symmetric functions from the operator `D_d^1`

This file proves that Macdonald's symmetric functions `P_λ` exist over `ℚ(q,t)`, given the identity
`macdonald1995_vi_eq_3_12_kernel_identity_d1` of the operator `D_d^1` in every degree `d`. That
identity is proved in `KernelIdentity.lean`, and `MacdonaldExists.lean` combines the two. The
argument is the one of Macdonald VI (4.7): `D_d^1` is triangular for the monomial basis, has
distinct eigenvalues, and is self-adjoint for the scalar product `⟨ , ⟩_{q,t}`. For a degree `d`,
`Λ^d` is the space of homogeneous elements of degree `d` of `Λ_F`, and `toPoly d` is the
evaluation into `d` variables, injective on `Λ^d` (`toPoly_injective_of_homogeneous`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI §§2–4:
(2.11), (2.12), (2.21), (3.4)–(3.12), (4.1), (4.3), (4.6), (4.7).

* `SymFun.macdonald1995_vi_sec_3_macd_preserves_degree`: `D_n^r` sends a symmetric polynomial homogeneous of degree `k` to
  a polynomial homogeneous of degree `k` (Macdonald VI, the sentence after (3.6)).
* `SymFun.macE q t d`: the linear operator on `Λ_F` with values in `Λ^d` such that
  `toPoly d (macE q t d f) = D_d^1 (toPoly d f)` for `f ∈ Λ^d` (`SymFun.toPoly_macE`). By
  Macdonald VI (4.1) and (4.3), the operator `E` of VI (4.3) is
  `t^{-d} macE q t d - Σ_{i=1}^d t^{-i}` on `Λ^d`.
* `SymFun.macEigen q t d λ = Σ_{i=1}^d q^{λ_i} t^{d-i}`, the coefficient of `m_λ` in
  `D_d^1 m_λ` (Macdonald VI (3.10)). `SymFun.macdonald1995_vi_sec_3_eigenvalues_distinct`: over `ℚ(q,t)` these are
  pairwise distinct on the partitions of `d`.
* `SymFun.macdonald1995_vi_eq_3_12_kernel_identity_d1 q t d`: for every partition `μ` of length at most `d`,
  `D_d^1 g_μ = Σ_λ c_{λμ} g_λ` in `d` variables, where `c_{λμ}` is the coefficient of `x^μ` in
  `D_d^1 m_λ` and the sum is over the partitions `λ` of `|μ|` of length at most `d`. This is
  the coefficient of `X m_μ(y)` in Macdonald VI (3.12) for `n = d`, with
  `Π(x, y; q, t) = Σ_λ g_λ(x) m_λ(y)` (VI (2.21)). Its proof is not in this file.
* `SymFun.macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity`: if `q^r ≠ 1` and `t^r ≠ 1` for `r ≥ 1` and `macdonald1995_vi_eq_3_12_kernel_identity_d1 q t d`
  holds, then `⟨macE f, g⟩_{q,t} = ⟨f, macE g⟩_{q,t}` for `f, g ∈ Λ^d` (Macdonald VI (3.11),
  (4.6)).
* `SymFun.isTriangularSelfAdjoint_macE` and `SymFun.macdonald1995_vi_eq_4_7_existence_of_kernel_identity`: over
  `ℚ(q,t)`, if `macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d` holds for every `d`, then a family satisfying
  (a) and (b) of Macdonald VI (4.7) exists. The proof is the one of VI (4.7), with `macE q t d`
  on `Λ^d` in place of `E`.

Proof of `macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity`. Let `λ, μ, ν` run over the partitions of `d`. By `macdonald1995_vi_eq_3_12_kernel_identity_d1`
and the injectivity of `toPoly d` on `Λ^d`, `macE g_μ = Σ_λ c_{λμ} g_λ`. By Macdonald VI (2.11),
`⟨g_λ, m_ν⟩_{q,t} = δ_{λν}` and `⟨g_μ, f⟩_{q,t} = [x^μ] f(x_1, …, x_d)`, so
`⟨macE g_μ, m_ν⟩_{q,t} = c_{νμ} = ⟨g_μ, macE m_ν⟩_{q,t}`. The `m_ν` span `Λ^d`
(`eq_sum_monomialSF`), and so do the `g_μ` (VI (2.12)): `f - Σ_μ ⟨f, m_μ⟩_{q,t} g_μ` is
orthogonal to every `m_ν`, hence to `Λ^d`, hence `0`, because `z_ρ(q,t) ≠ 0` for every `ρ`.
Bilinearity gives the identity on `Λ^d`.
-/

open Finset MvPolynomial

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-! ### Homogeneity of `D_n^r` -/

/-- Over a domain, if `p ≠ 0` is homogeneous of degree `a` and `p g` is homogeneous of degree
`a + b`, then `g` is homogeneous of degree `b`. -/
theorem isHomogeneous_of_mul_left {σ R : Type*} [CommRing R] [IsDomain R]
    {p g : MvPolynomial σ R} {a b : ℕ} (hp : p.IsHomogeneous a) (hp0 : p ≠ 0)
    (h : (p * g).IsHomogeneous (a + b)) : g.IsHomogeneous b := by
  have key : ∀ j, homogeneousComponent (a + j) (p * g) = p * homogeneousComponent j g := by
    intro j
    conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
    have hterm : ∀ i ∈ range (g.totalDegree + 1),
        homogeneousComponent (a + j) (p * homogeneousComponent i g) =
          if i = j then p * homogeneousComponent j g else 0 := by
      intro i _
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
        (hp.mul (homogeneousComponent_isHomogeneous i g)))]
      by_cases hij : i = j
      · rw [if_pos (by rw [hij]), if_pos hij, hij]
      · rw [if_neg (by omega), if_neg hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · rw [Finset.mem_range, not_lt] at hj
      rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
  intro e hce
  by_contra hne
  have hdeg : e.degree ≠ b := by rwa [Finsupp.degree_eq_weight_one]
  have h1 : homogeneousComponent e.degree g ≠ 0 := by
    intro h0
    apply hce
    have h2 := congrArg (coeff e) h0
    rwa [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at h2
  have h2 := key e.degree
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 h), if_neg (by omega)] at h2
  exact h1 ((mul_eq_zero.1 h2.symm).resolve_left hp0)

/-- `a_δ = Π_{i < j} (x_i - x_j)` is homogeneous. -/
theorem isHomogeneous_vandermondeProd (n : ℕ) :
    (vandermondeProd n F).IsHomogeneous (∑ i : Fin n, ∑ _j ∈ Ioi i, 1) :=
  IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
    (isHomogeneous_X F i).sub (isHomogeneous_X F j)

/-- `T_{u, x_I}` sends a homogeneous polynomial of degree `k` to one of degree `k`. -/
theorem isHomogeneous_shiftOp {n : ℕ} (u : F) (I : Finset (Fin n))
    {p : MvPolynomial (Fin n) F} {k : ℕ} (hp : p.IsHomogeneous k) :
    (shiftOp u I p).IsHomogeneous k := by
  intro e hce
  rw [coeff_shiftOp] at hce
  exact hp (right_ne_zero_of_mul hce)

/-- **`D_n^r` preserves degrees** (Macdonald VI §3, p. 316, the sentence after (3.6), which has no
number). If `f` is a symmetric polynomial in `n` variables, homogeneous of degree `k`, then
`D_n^r f` is homogeneous of degree `k`. The book reads this off (3.6). Here: `a_δ D_n^r f` is
`Σ_{|I| = r} (T_{t, x_I} a_δ) (T_{q, x_I} f)` by (3.4)_r, so it is homogeneous of degree
`deg a_δ + k`, and `a_δ ≠ 0` is homogeneous. -/
theorem macdonald1995_vi_sec_3_macd_preserves_degree {n r : ℕ} {q t : F} {f : MvPolynomial (Fin n) F} {k : ℕ}
    (hf : f.IsSymmetric) (hk : f.IsHomogeneous k) : (macD n r q t f).IsHomogeneous k := by
  have hV := isHomogeneous_vandermondeProd (F := F) n
  refine isHomogeneous_of_mul_left hV vandermondeProd_ne_zero ?_
  rw [macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf, macDNum]
  exact IsHomogeneous.sum _ _ _ fun I _ =>
    (isHomogeneous_shiftOp t I hV).mul (isHomogeneous_shiftOp q I hk)

/-! ### The operator `E` on `Λ^d` -/

/-- `D_d^1` on `Λ^d`, read in `d` variables. For `f ∈ Λ_F` with component `f_d` of degree `d`,
let `y ∈ F[E_1, …, E_d]` be the polynomial with `y(e_1, …, e_d) = D_d^1 (toPoly d f_d)`
(`esymmAlgEquiv`). Then `macE q t d f` is the component of degree `d` of `y(e_1, …, e_d) ∈ Λ_F`.
It is homogeneous of degree `d` (`isHomogeneous_macE`), and
`toPoly d (macE q t d f) = D_d^1 (toPoly d f)` for `f ∈ Λ^d` (`toPoly_macE`). -/
def macE (q t : F) (d : ℕ) : SymFun F →ₗ[F] SymFun F :=
  weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d ∘ₗ (eAlgHom (F := F) d).toLinearMap ∘ₗ
    (esymmAlgEquiv (Fin d) F (Fintype.card_fin d)).symm.toLinearMap ∘ₗ macDLin d 1 q t ∘ₗ
    ((toPoly d).codRestrict (symmetricSubalgebra (Fin d) F)
      fun f => (mem_symmetricSubalgebra _).2 (toPoly_isSymmetric d f)).toLinearMap ∘ₗ
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d

/-- `macE q t d f` is homogeneous of degree `d` for every `f`, so `macE q t d` maps `Λ^d` to
`Λ^d`. -/
theorem isHomogeneous_macE (q t : F) (d : ℕ) (f : SymFun F) : IsHomogeneous (macE q t d f) d :=
  weightedHomogeneousComponent_isWeightedHomogeneous d _

/-- For `f` homogeneous of degree `d`, `toPoly d (macE q t d f) = D_d^1 (toPoly d f)`. -/
theorem toPoly_macE [CharZero F] (q t : F) {d : ℕ} {f : SymFun F} (hf : IsHomogeneous f d) :
    toPoly d (macE q t d f) = macD d 1 q t (toPoly d f) := by
  have hD : (macD d 1 q t (toPoly d f)).IsHomogeneous d :=
    macdonald1995_vi_sec_3_macd_preserves_degree (toPoly_isSymmetric d f) (isHomogeneous_toPoly d hf)
  have hcomp : ∀ y, toPoly d (eAlgHom d y) =
      (esymmAlgHom (Fin d) F d y : MvPolynomial (Fin d) F) := fun y => by
    have h := congrArg (fun φ => φ y) (toPoly_comp_eAlgHom (F := F) d)
    simpa using h
  have hsymm : ∀ z, esymmAlgHom (Fin d) F d
      ((esymmAlgEquiv (Fin d) F (Fintype.card_fin d)).symm z) = z :=
    fun z => by
      have h := AlgEquiv.apply_symm_apply (esymmAlgEquiv (Fin d) F (Fintype.card_fin d)) z
      rwa [esymmAlgEquiv_apply] at h
  simp only [macE, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, IsWeightedHomogeneous.weightedHomogeneousComponent_same hf]
  rw [toPoly_weightedHomogeneousComponent, hcomp, hsymm, coe_macDLin_apply, AlgHom.coe_codRestrict,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hD), if_pos rfl]

/-! ### The eigenvalues -/

/-- `Σ_{i=1}^d q^{λ_i} t^{d-i}`, the coefficient of `m_λ` in `D_d^1 m_λ` (Macdonald VI (3.10),
`macdonald1995_vi_eq_3_10_macd_one_eigenvalue`). -/
def macEigen (q t : F) (d : ℕ) (lam : YoungDiagram) : F :=
  ∑ i : Fin d, q ^ lam.rowLen i * t ^ (d - 1 - i)

/-- The polynomial `Σ_{i=1}^d X_0^{λ_i} X_1^{d-i}` in `ℚ[X_0, X_1]`. -/
def eigenPoly (d : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin 2) ℚ :=
  ∑ i : Fin d, X 0 ^ lam.rowLen i * X 1 ^ (d - 1 - i)

/-- `x e_0 + y e_1 = x' e_0 + y' e_1` in `Fin 2 →₀ ℕ` if and only if `x = x'` and `y = y'`. -/
theorem single_add_single_eq_iff {x y x' y' : ℕ} :
    Finsupp.single (0 : Fin 2) x + Finsupp.single 1 y =
      Finsupp.single 0 x' + Finsupp.single 1 y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For `i < d` (rows numbered from `0`), the coefficient of `X_0^a X_1^{d-1-i}` in
`eigenPoly d λ` is `1` if `λ.rowLen i = a` and `0` otherwise. -/
theorem coeff_eigenPoly (d : ℕ) (lam : YoungDiagram) (i : Fin d) (a : ℕ) :
    coeff (Finsupp.single 0 a + Finsupp.single 1 (d - 1 - i)) (eigenPoly d lam) =
      if lam.rowLen i = a then 1 else 0 := by
  simp only [eigenPoly, coeff_sum, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp only [single_add_single_eq_iff, and_true]
  · intro j _ hji
    rw [if_neg]
    intro heq
    have h := (single_add_single_eq_iff.1 heq).2
    have hj := j.isLt
    have hi := i.isLt
    have hne : (j : ℕ) ≠ i := fun h' => hji (Fin.ext h')
    omega
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `macEigen macQ macT d λ` is the image of `eigenPoly d λ` in `ℚ(q,t)`. -/
theorem macEigen_eq_algebraMap (d : ℕ) (lam : YoungDiagram) :
    macEigen macQ macT d lam = algebraMap (MvPolynomial (Fin 2) ℚ) QQt (eigenPoly d lam) := by
  simp [macEigen, eigenPoly, macQ, macT]

/-- **The eigenvalues are distinct** (Macdonald VI §3, p. 317, "which are visibly all distinct",
after (3.10), which has no number there). Over `ℚ(q,t)`, for partitions `λ ≠ μ` of `d`,
`Σ_{i=1}^d q^{λ_i} t^{d-i} ≠ Σ_{i=1}^d q^{μ_i} t^{d-i}`. The monomials `q^{λ_i} t^{d-i}`,
`i = 1, …, d`, are distinct, so the coefficient of `q^{λ_i} t^{d-i}` in the left side is `1`, and
in the right side it is `1` if `μ_i = λ_i` and `0` otherwise. -/
theorem macdonald1995_vi_sec_3_eigenvalues_distinct {d : ℕ} (lam μ : YoungDiagram) (hlam : lam.size = d)
    (hμ : μ.size = d) (hne : lam ≠ μ) : macEigen macQ macT d lam ≠ macEigen macQ macT d μ := by
  intro h
  apply hne
  have hP : eigenPoly d lam = eigenPoly d μ := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    rw [← macEigen_eq_algebraMap, ← macEigen_eq_algebraMap, h]
  have hrow : ∀ i : Fin d, lam.rowLen i = μ.rowLen i := by
    intro i
    have h1 := congrArg (coeff (Finsupp.single 0 (lam.rowLen i) + Finsupp.single 1 (d - 1 - i)))
      hP
    rw [coeff_eigenPoly, coeff_eigenPoly, if_pos rfl] at h1
    split_ifs at h1 with h2
    · exact h2.symm
    · exact absurd h1 one_ne_zero
  refine YoungDiagram.expVec_injOn (N := d) (by rw [← hlam]; exact YoungDiagram.length_le_size lam)
    (by rw [← hμ]; exact YoungDiagram.length_le_size μ) ?_
  ext i
  simp [expVec, hrow]

/-! ### Self-adjointness -/

/-- **The kernel identity for `D_d^1`** (Macdonald VI (3.12), p. 317, in the form of a coefficient).
For every partition `μ` of length at most `d`, in `d` variables, `D_d^1 g_μ = Σ_λ c_{λμ} g_λ`,
where `c_{λμ}` is the coefficient of `x^μ` in `D_d^1 m_λ` and the sum is over the partitions `λ`
of `|μ|` of length at most `d`. The book's (3.12) is `D_x Π = D_y Π` for the generating
operators in `n` variables, with `Π(x, y; q, t) = Σ_λ g_λ(x) m_λ(y)` (VI (2.21), p. 314). This
`Prop` is the coefficient of `X m_μ(y)` for `n = d`. -/
def macdonald1995_vi_eq_3_12_kernel_identity_d1 (q t : F) (d : ℕ) : Prop :=
  ∀ (μ : YoungDiagram), μ.length ≤ d → ∀ s : Finset YoungDiagram,
    (∀ lam, lam ∈ s ↔ lam.size = μ.size ∧ lam.length ≤ d) →
    macD d 1 q t (toPoly d (gProd q t μ)) =
      ∑ lam ∈ s, coeff (expVec μ d) (macD d 1 q t (msymmPoly d lam)) • toPoly d (gProd q t lam)

/-- `⟨f, Σ_i c_i g_i⟩ = Σ_i c_i ⟨f, g_i⟩`. -/
theorem diagForm_sum_smul_right {ι : Type*} (w : PowType → F) (f : SymFun F) (s : Finset ι)
    (c : ι → F) (g : ι → SymFun F) :
    diagForm w f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * diagForm w f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diagForm_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, diagForm_add_right, diagForm_smul_right, ih]

/-- `⟨Σ_i c_i g_i, f⟩ = Σ_i c_i ⟨g_i, f⟩`. -/
theorem diagForm_sum_smul_left {ι : Type*} (w : PowType → F) (f : SymFun F) (s : Finset ι)
    (c : ι → F) (g : ι → SymFun F) :
    diagForm w (∑ i ∈ s, c i • g i) f = ∑ i ∈ s, c i * diagForm w (g i) f := by
  rw [diagForm_comm, diagForm_sum_smul_right]
  exact Finset.sum_congr rfl fun i _ => by rw [diagForm_comm]

/-- `⟨f, Σ_i c_i g_i⟩_{q,t} = Σ_i c_i ⟨f, g_i⟩_{q,t}`. -/
theorem macForm_sum_smul_right {ι : Type*} (q t : F) (f : SymFun F) (s : Finset ι)
    (c : ι → F) (g : ι → SymFun F) :
    macForm q t f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * macForm q t f (g i) :=
  diagForm_sum_smul_right _ _ _ _ _

/-- `⟨Σ_i c_i g_i, f⟩_{q,t} = Σ_i c_i ⟨g_i, f⟩_{q,t}`. -/
theorem macForm_sum_smul_left {ι : Type*} (q t : F) (f : SymFun F) (s : Finset ι)
    (c : ι → F) (g : ι → SymFun F) :
    macForm q t (∑ i ∈ s, c i • g i) f = ∑ i ∈ s, c i * macForm q t (g i) f :=
  diagForm_sum_smul_left _ _ _ _ _

/-- A cell `(i, j)` of `λ` has `i < |λ|` and `j < |λ|`. -/
theorem cell_lt_size {lam : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ lam) :
    i < lam.size ∧ j < lam.size := by
  constructor
  · have hsub : (range (i + 1)).image (fun a => (a, j)) ⊆ lam.cells := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      exact lam.up_left_mem (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) le_rfl h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
      Finset.card_range] at hc
    exact hc
  · have hsub : (range (j + 1)).image (fun b => (i, b)) ⊆ lam.cells := by
      intro c hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
      exact lam.up_left_mem le_rfl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) h
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
      Finset.card_range] at hc
    exact hc

/-- There are finitely many partitions of `d`: their sets of cells lie in
`{0, …, d-1} × {0, …, d-1}`. -/
theorem finite_size_eq (d : ℕ) : {lam : YoungDiagram | lam.size = d}.Finite := by
  refine Set.Finite.of_finite_image (f := YoungDiagram.cells) ?_
    (fun a _ b _ h => YoungDiagram.ext h)
  refine ((range d ×ˢ range d).powerset.finite_toSet).subset ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  rintro ⟨i, j⟩ hc
  have h := cell_lt_size hc
  rw [Set.mem_setOf_eq] at hlam
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

/-- Some finite set consists of the partitions of `d`, which have length at most `d`. -/
theorem exists_finset_partitions (d : ℕ) :
    ∃ s : Finset YoungDiagram, ∀ lam, lam ∈ s ↔ lam.size = d ∧ lam.length ≤ d :=
  ⟨(finite_size_eq d).toFinset, fun lam => by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h, h ▸ YoungDiagram.length_le_size lam⟩, fun h => h.1⟩⟩

variable [CharZero F]

/-- In characteristic `0`, `z_ρ(q,t) ≠ 0` when `q^r ≠ 1` and `t^r ≠ 1` for every `r ≥ 1`. -/
theorem macWeight_ne_zero {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1) (ρ : PowType) : macWeight q t ρ ≠ 0 := by
  unfold macWeight PowType.zee Finsupp.prod
  refine mul_ne_zero ?_ ?_
  · rw [Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun k _ =>
      Nat.mul_ne_zero (pow_ne_zero _ k.ne_zero) (Nat.factorial_ne_zero _)
  · exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _
      (div_ne_zero (sub_ne_zero.2 (hq k k.pos).symm) (sub_ne_zero.2 (ht k k.pos).symm))

/-- Let `q^r ≠ 1` and `t^r ≠ 1` for every `r ≥ 1`. If `h` is homogeneous of degree `d` and
`⟨h, y⟩_{q,t} = 0` for every `y` homogeneous of degree `d`, then `h = 0`. -/
theorem eq_zero_of_macForm_eq_zero {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1) {d : ℕ} {h : SymFun F} (hh : IsHomogeneous h d)
    (H : ∀ y : SymFun F, IsHomogeneous y d → macForm q t h y = 0) : h = 0 := by
  ext ρ
  rw [coeff_zero]
  by_cases hρ : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = d
  · have h1 := H _ (isWeightedHomogeneous_monomial _ ρ (1 : F) hρ)
    rw [macForm, diagForm_comm, diagForm_eq_sum_of_subset _ support_monomial_subset,
      Finset.sum_singleton, coeff_monomial, if_pos rfl, one_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (macWeight_ne_zero hq ht ρ)
  · exact hh.coeff_eq_zero ρ hρ

/-- **The `g_λ` span `Λ^d`** (Macdonald VI (2.11), (2.12), p. 311). Let `q^r ≠ 1` and `t^r ≠ 1` for
every `r ≥ 1`. Every `f` homogeneous of degree `d` is `Σ_λ ⟨f, m_λ⟩_{q,t} g_λ`, the sum over the
partitions `λ` of `d`. -/
theorem macdonald1995_vi_eq_2_11_expansion_in_g {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1) {d : ℕ} {s : Finset YoungDiagram}
    (hs : ∀ lam, lam ∈ s ↔ lam.size = d ∧ lam.length ≤ d) {f : SymFun F}
    (hf : IsHomogeneous f d) :
    f = ∑ lam ∈ s, macForm q t f (monomialSF lam) • gProd q t lam := by
  have hsize : ∀ lam ∈ s, lam.size = d := fun lam h => ((hs lam).1 h).1
  have hh : IsHomogeneous (f - ∑ lam ∈ s, macForm q t f (monomialSF lam) • gProd q t lam) d := by
    refine isHomogeneous_iff_mem.2 (Submodule.sub_mem _ hf
      (Submodule.sum_mem _ fun lam hlam => Submodule.smul_mem _ _ ?_))
    have h := isHomogeneous_gProd q t lam
    rw [hsize lam hlam] at h
    exact h
  have hm : ∀ ν ∈ s, macForm q t
      (f - ∑ lam ∈ s, macForm q t f (monomialSF lam) • gProd q t lam) (monomialSF ν) = 0 := by
    intro ν hν
    rw [macForm, diagForm_sub_left, ← macForm, ← macForm, macForm_sum_smul_left]
    simp only [macdonald1995_vi_eq_2_11_g_dual_to_monomial hq ht, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ν (fun _ _ hb => if_neg hb) (fun h => absurd hν h), if_pos rfl,
      sub_self]
  refine (sub_eq_zero.1 (eq_zero_of_macForm_eq_zero hq ht hh fun y hy => ?_))
  rw [eq_sum_monomialSF hy, macForm_sum_smul_right]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hν
  rw [hm ν ((hs ν).2 ⟨size_eq_of_monCoeff_ne_zero hy h1 h2, h1⟩), mul_zero]

/-- For `|ν| = d`, the coefficient of `m_μ` in `macE q t d m_ν`, read in `d` variables, is the
coefficient of `x^μ` in `D_d^1 m_ν(x_1, …, x_d)`. -/
theorem monCoeff_macE_monomialSF (q t : F) {d : ℕ} {ν : YoungDiagram} (hν : ν.size = d)
    (μ : YoungDiagram) :
    monCoeff d μ (macE q t d (monomialSF ν)) =
      coeff (expVec μ d) (macD d 1 q t (msymmPoly d ν)) := by
  subst hν
  rw [monCoeff, toPoly_macE q t (isHomogeneous_monomialSF ν), toPoly_monomialSF]

/-- **Self-adjointness of `D_d^1` on `Λ^d`** (Macdonald VI (3.11), p. 317, and (4.6), p. 322). Let
`F` have characteristic `0`, let `q^r ≠ 1` and `t^r ≠ 1` for every `r ≥ 1`, and assume
`macdonald1995_vi_eq_3_12_kernel_identity_d1 q t d`. For `f, g` homogeneous of degree `d`,
`⟨macE q t d f, g⟩_{q,t} = ⟨f, macE q t d g⟩_{q,t}`. The book proves (3.11) by (3.12) in `n`
variables and deduces (4.6) for `E`. Here the identity is the hypothesis and `macE` is `D_d^1`. -/
theorem macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1) {d : ℕ} (hK : macdonald1995_vi_eq_3_12_kernel_identity_d1 q t d) {f g : SymFun F}
    (hf : IsHomogeneous f d) (hg : IsHomogeneous g d) :
    macForm q t (macE q t d f) g = macForm q t f (macE q t d g) := by
  obtain ⟨s, hs⟩ := exists_finset_partitions d
  have hsize : ∀ lam ∈ s, lam.size = d := fun lam h => ((hs lam).1 h).1
  have hgd : ∀ lam ∈ s, IsHomogeneous (gProd q t lam) d := fun lam hlam => by
    have h := isHomogeneous_gProd q t lam
    rw [hsize lam hlam] at h
    exact h
  have hEg : ∀ μ ∈ s, macE q t d (gProd q t μ) =
      ∑ lam ∈ s, coeff (expVec μ d) (macD d 1 q t (msymmPoly d lam)) • gProd q t lam := by
    intro μ hμ
    refine toPoly_injective_of_homogeneous le_rfl (isHomogeneous_macE q t d _)
      (isHomogeneous_iff_mem.2 (Submodule.sum_mem _ fun lam hlam =>
        Submodule.smul_mem _ _ (hgd lam hlam))) ?_
    rw [toPoly_macE q t (hgd μ hμ), map_sum]
    simp only [map_smul]
    exact hK μ (by rw [← hsize μ hμ]; exact YoungDiagram.length_le_size μ) s
      (fun lam => by rw [hsize μ hμ]; exact hs lam)
  have hbasis : ∀ μ ∈ s, ∀ ν ∈ s, macForm q t (macE q t d (gProd q t μ)) (monomialSF ν) =
      macForm q t (gProd q t μ) (macE q t d (monomialSF ν)) := by
    intro μ hμ ν hν
    rw [hEg μ hμ, macForm_sum_smul_left, macForm_gProd_eq_monCoeff hq ht, hsize μ hμ,
      monCoeff_macE_monomialSF q t (hsize ν hν)]
    simp only [macdonald1995_vi_eq_2_11_g_dual_to_monomial hq ht, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ν (fun _ _ hb => if_neg hb) (fun h => absurd hν h), if_pos rfl]
  have hleft : ∀ μ ∈ s, ∀ y, IsHomogeneous y d →
      macForm q t (macE q t d (gProd q t μ)) y = macForm q t (gProd q t μ) (macE q t d y) := by
    intro μ hμ y hy
    rw [eq_sum_monomialSF hy, map_sum]
    simp only [map_smul]
    rw [macForm_sum_smul_right, macForm_sum_smul_right]
    refine Finset.sum_congr rfl fun ν hν => ?_
    obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hν
    rw [hbasis μ hμ ν ((hs ν).2 ⟨size_eq_of_monCoeff_ne_zero hy h1 h2, h1⟩)]
  rw [macdonald1995_vi_eq_2_11_expansion_in_g hq ht hs hf, map_sum]
  simp only [map_smul]
  rw [macForm_sum_smul_left, macForm_sum_smul_left]
  exact Finset.sum_congr rfl fun μ hμ => by rw [hleft μ hμ g hg]

/-! ### The Macdonald family -/

/-- `q^r ≠ 1` in `ℚ(q,t)` for `r ≥ 1`. -/
theorem macQ_pow_ne_one {r : ℕ} (hr : 0 < r) : macQ ^ r ≠ 1 := by
  intro h
  have hp : (X 0 ^ r : MvPolynomial (Fin 2) ℚ) = 1 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    simpa [macQ] using h
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) hp
  simp [zero_pow hr.ne'] at this

/-- `t^r ≠ 1` in `ℚ(q,t)` for `r ≥ 1`. -/
theorem macT_pow_ne_one {r : ℕ} (hr : 0 < r) : macT ^ r ≠ 1 := by
  intro h
  have hp : (X 1 ^ r : MvPolynomial (Fin 2) ℚ) = 1 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    simpa [macT] using h
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) hp
  simp [zero_pow hr.ne'] at this

/-- **The hypotheses of the existence proof of Macdonald VI (4.7).** Over `ℚ(q,t)`, if
`macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d` holds, then `macE macQ macT d` maps `Λ^d` to `Λ^d`, is triangular on
the `m_λ` with `|λ| = d` (VI (3.9)), has diagonal entries `Σ_{i=1}^d q^{λ_i} t^{d-i}` (VI (3.10)),
which are pairwise distinct, and is self-adjoint for `⟨ , ⟩_{q,t}` on `Λ^d` (VI (3.11), (4.6)). -/
theorem isTriangularSelfAdjoint_macE (d : ℕ) (hK : macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d) :
    IsTriangularSelfAdjoint (macWeight macQ macT) d (macE macQ macT d)
      (macEigen macQ macT d) where
  hom f _ := isHomogeneous_macE macQ macT d f
  tri lam μ hlam hμ h := by
    rw [monCoeff_macE_monomialSF macQ macT hlam] at h
    exact macdonald1995_vi_eq_3_7_macd_triangular (by rw [← hlam]; exact YoungDiagram.length_le_size lam)
      hμ h
  diag lam hlam := by
    rw [monCoeff_macE_monomialSF macQ macT hlam, macdonald1995_vi_eq_3_10_macd_one_eigenvalue]
    rfl
  dist := macdonald1995_vi_sec_3_eigenvalues_distinct
  self _ _ hf hg := macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity (fun _ hr => macQ_pow_ne_one hr)
    (fun _ hr => macT_pow_ne_one hr) hK hf hg

/-- **Existence of the Macdonald symmetric functions** (Macdonald VI (4.7), p. 322, existence part).
If `macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d` holds for every `d`, then some family
`P` over `ℚ(q,t)` satisfies (a) and (b) of VI (4.7). The book's proof uses `E` of (4.3). Here it
uses `macE macQ macT d` on `Λ^d` instead. -/
theorem macdonald1995_vi_eq_4_7_existence_of_kernel_identity (hK : ∀ d, macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d) :
    ∃ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P :=
  exists_isOrthoTriangular_of_operators fun d => isTriangularSelfAdjoint_macE d (hK d)

end SymFun
