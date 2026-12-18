import StanleyConj.KnopInterp

/-!
# The extra vanishing of the integral shifted Macdonald functions

`MacCongruence.okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing`: for the integral shifted Macdonald functions
`J#_μ` (`IsShiftedMacJ`), `J#_μ(q^λ) = 0` unless `μ ⊆ λ` (Knop's extra vanishing, in the form of
Okounkov's Proposition 4.6, which reproves it). Its
consequence `shiftedLR_eq_zero_of_not_le`
(`d^λ_{μν} = 0` unless `μ ⊆ λ`) is at the end. The file imports `KnopInterp.lean`, which is
downstream of `MacCongruence.lean`.

**Sources.**
* F. Knop, *Symmetric and non-symmetric quantum Capelli polynomials*, Comment. Math. Helv. 72
  (1997), 84–100, arXiv:q-alg/9603028v1, §4: Theorem 4.4 and Theorem 4.5, stated there for the
  non-symmetric `E_λ`. The symmetric case is the remark that closes §4 (it refers to Knop–Sahi).
* A. Okounkov, *(Shifted) Macdonald polynomials: q-integral representation and combinatorial
  formula*, Compositio Math. 112 (1998), 147–182, arXiv:q-alg/9605013v2: Proposition 4.6
  (vanishing property).

The proof below is the symmetric case of Knop's argument, arranged as an induction on `|λ|`.

## Notation

As in `KnopInterp.lean`: `n + 1` variables, Knop's points `ν̄` for compositions
`ν : Fin (n + 1) → ℕ`, Knop's symmetric interpolation polynomial `P_μ` (Theorem 2.4 (b)), the
operators `H_i` (`hecke`), `Φ` (`phi`), `Y_a = H_a ⋯ H_{n-1} Φ H_0 ⋯ H_{a-1}` (`Yop`) and `Ξ_a`
(`Xi`, defined by `z_a Ξ_a f = f + Y_a f`).

* `Generic q t`: the hypotheses on `q, t ∈ K` of `KnopInterp.lean`, namely `q, t ≠ 0`, `t ≠ 1`
  and `q^a t^b ≠ 1` for `a ≥ 1`, `b ≥ 0`.
* `𝒫_λ` (`orbitSpace q t λ`): Knop's space of the polynomials of degree at most `|λ|` that vanish
  at `μ̄` for every composition `μ` with `|μ| ≤ |λ|` outside the orbit `Wλ` of `λ` under
  permutations.

* `geCount ν x = #{i : ν_i ≥ x}`. For a partition `ν` and `x ≥ 1` it is the length of column
  `x - 1` (columns from `0`).
* `Contained μ ν`: `geCount μ x ≤ geCount ν x` for every `x`. It depends only on the orbits of `μ`
  and `ν` under permutations (`contained_iff_of_inOrbit`), and for partitions it is the inclusion
  `μ_i ≤ ν_i` of diagrams (`le_of_contained`).

## Proof

Fix a partition `μ` and put `f = P_μ`, `e_ν = Σ_a ν̄_a^{-1}`.
1. (`eval_Yop_eq_zero`) Let `λ` be a composition with `¬ Contained μ λ`, and suppose that `f`
   vanishes at `ρ̄` for every `ρ` with `|ρ| < |λ|` and `¬ Contained μ ρ`. Then `(Y_a f)(λ̄) = 0`.
   The set of these `ρ` is stable under permutations, so by Lemma 3.1 (`knop_q_alg_9603028v1_lem_3_1_hecke_eval`) the
   polynomial `g = H_0 ⋯ H_{a-1} f` vanishes at the same points. For `ν` in the orbit `Wλ`,
   `(Φ g)(ν̄) = 0` if `ν_n = 0`, and `(Φ g)(ν̄) = (ν̄_n - t^{-n}) g((ν*)‾)` otherwise
   (`eval_phi_bar`), where `|ν*| = |λ| - 1` and `geCount (ν*) ≤ geCount ν` (`geCount_star_le`), so
   `¬ Contained μ (ν*)`. Hence `Φ g` vanishes on `Wλ`, and by Lemma 3.1 again so does
   `Y_a f = H_a ⋯ H_{n-1} Φ g`.
2. Then `(Ξ_a f)(λ̄) = λ̄_a^{-1} f(λ̄)` (`eval_Xi_bar`), from `z_a Ξ_a f = f + Y_a f`.
3. (`eval_P_eq_zero_of_not_contained`) Induction on `|λ|` for `¬ Contained μ λ`. By symmetry of
   `f`, `λ` may be taken to be a partition. If `|λ| ≤ |μ|`, then `λ ≠ μ` and `f(λ̄) = 0` by the
   definition of `P_μ`. Otherwise `Σ_a Ξ_a f = e_μ f` (Knop, Corollary 3.8 for `p = e_1`,
   `sum_Xi_of_mem_orbitSpace'`), and evaluation at `λ̄` with step 2 gives `e_λ f(λ̄) = e_μ f(λ̄)`.
   Over `ℚ(q,t)`, `e_λ ≠ e_μ` for partitions `λ ≠ μ` (`sum_bar_inv_ne`): the polynomial
   `q^M e_λ = Σ_a q^{M - λ_a} t^a` determines `λ`.
4. (`okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing`) In `N = ℓ(λ) + ℓ(μ) + 1` variables, the bridge
   `toPoly_shiftedMacJ_eq_smul_P` writes `φ_N(J#_μ)` as a multiple of `P_μ`, and
   `J#_μ(q^λ) = φ_N(J#_μ)(λ̄)` (`eval_knopPoint`).
-/

open MvPolynomial

noncomputable section

namespace KnopInterp

variable {K : Type*} [Field K]

/-! ## Containment of compositions -/

section Contained

variable {m : ℕ}

/-- `geCount ν x = #{i : ν_i ≥ x}`. -/
def geCount (nu : Fin m → ℕ) (x : ℕ) : ℕ := ∑ i, if x ≤ nu i then 1 else 0

/-- `#{i : μ_i ≥ x} ≤ #{i : ν_i ≥ x}` for every `x`: the partition in the orbit of `μ` is
contained in the partition in the orbit of `ν`. -/
def Contained (mu nu : Fin m → ℕ) : Prop := ∀ x, geCount mu x ≤ geCount nu x

theorem geCount_comp_perm (nu : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (x : ℕ) :
    geCount (nu ∘ σ) x = geCount nu x :=
  Equiv.sum_comp σ (fun i => if x ≤ nu i then 1 else 0)

theorem contained_comp_perm_iff {mu nu : Fin m → ℕ} (σ : Equiv.Perm (Fin m)) :
    Contained mu (nu ∘ σ) ↔ Contained mu nu := by
  simp only [Contained, geCount_comp_perm]

/-- If `ν` lies in the orbit of `λ` under permutations, then `Contained μ ν` holds if and only if
`Contained μ λ` holds. -/
theorem contained_iff_of_inOrbit {mu lam nu : Fin m → ℕ} (h : InOrbit lam nu) :
    Contained mu nu ↔ Contained mu lam := by
  obtain ⟨σ, rfl⟩ := h
  exact contained_comp_perm_iff σ

theorem contained_refl (mu : Fin m → ℕ) : Contained mu mu := fun _ => le_rfl

/-- `#{i : (ν*)_i ≥ x} ≤ #{i : ν_i ≥ x}`, where `ν* = (ν_n - 1, ν_0, …, ν_{n-1})`. -/
theorem geCount_star_le {n : ℕ} (nu : Fin (n + 1) → ℕ) (x : ℕ) :
    geCount (star nu) x ≤ geCount nu x := by
  unfold geCount
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => if x ≤ nu i then 1 else 0)]
  simp only [star_zero, star_succ]
  have : (if x ≤ nu (Fin.last n) - 1 then 1 else 0) ≤ (if x ≤ nu (Fin.last n) then 1 else 0) := by
    split_ifs <;> omega
  rw [add_comm]
  exact Nat.add_le_add_left this _

/-- `Σ_{j < m} [j ≤ i] = i + 1`. -/
theorem sum_ite_le_eq (i : Fin m) : (∑ j : Fin m, if j ≤ i then 1 else 0) = (i : ℕ) + 1 := by
  rw [Finset.sum_boole]
  simp [Finset.filter_ge_eq_Iic]

/-- `Σ_{j < m} [j < i] = i`. -/
theorem sum_ite_lt_eq (i : Fin m) : (∑ j : Fin m, if j < i then 1 else 0) = (i : ℕ) := by
  rw [Finset.sum_boole]
  simp [Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- For partitions, `Contained μ ν` gives `μ_i ≤ ν_i` for every `i`. -/
theorem le_of_contained {mu nu : Fin m → ℕ} (hmu : Antitone mu) (hnu : Antitone nu)
    (h : Contained mu nu) (i : Fin m) : mu i ≤ nu i := by
  by_contra hlt
  push_neg at hlt
  have h1 : (i : ℕ) + 1 ≤ geCount mu (mu i) := by
    rw [← sum_ite_le_eq i]
    exact Finset.sum_le_sum fun j _ => by
      split_ifs with hj hj'
      · exact le_rfl
      · exact absurd (hmu hj) hj'
      · exact Nat.zero_le _
      · exact le_rfl
  have h2 : geCount nu (mu i) ≤ i := by
    rw [← sum_ite_lt_eq i]
    exact Finset.sum_le_sum fun j _ => by
      split_ifs with hj hj'
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le hlt (hj.trans (hnu (not_lt.mp hj')))) (lt_irrefl _)
      · exact Nat.zero_le _
      · exact le_rfl
  have := h (mu i)
  omega

end Contained

/-! ## Vanishing on permutation-stable sets of points -/

section VanishOn

variable {n : ℕ}

/-- `f` vanishes at `ν̄` for every `ν` with `S ν`. -/
def VanishOn (q t : K) (S : (Fin (n + 1) → ℕ) → Prop) (f : MvPolynomial (Fin (n + 1)) K) :
    Prop :=
  ∀ nu, S nu → eval (bar q t nu) f = 0

/-- `S ν` implies `S (ν ∘ σ)` for every permutation `σ`. -/
def PermStable {m : ℕ} (S : (Fin m → ℕ) → Prop) : Prop :=
  ∀ nu (σ : Equiv.Perm (Fin m)), S nu → S (nu ∘ σ)

/-- Lemma 3.1: `H_i` preserves vanishing on a permutation-stable set of points. -/
theorem VanishOn.hecke {q t : K} (hg : Generic q t) {S : (Fin (n + 1) → ℕ) → Prop}
    (hS : PermStable S) {f : MvPolynomial (Fin (n + 1)) K} (hf : VanishOn q t S f) (i : Fin n) :
    VanishOn q t S (hecke t i f) := fun nu hnu =>
  eval_hecke_eq_zero hg (hf nu hnu) (hf _ (hS nu _ hnu))

/-- For `Generic q t` and a permutation-stable set `S`, if `f` vanishes at `ν̄` for every `ν ∈ S`,
so does `H_{j_1} ⋯ H_{j_k} f` for every list `j_1, …, j_k`, where `H_j` is the identity for
`j ≥ n`. -/
theorem VanishOn.listProd {q t : K} (hg : Generic q t) {S : (Fin (n + 1) → ℕ) → Prop}
    (hS : PermStable S) (l : List ℕ) {f : MvPolynomial (Fin (n + 1)) K} (hf : VanishOn q t S f) :
    VanishOn q t S ((l.map (heckeN n t)).prod f) := by
  induction l with
  | nil => simpa using hf
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    unfold heckeN
    split_ifs
    · exact ih.hecke hg hS _
    · exact ih

/-- For `Generic q t` and a permutation-stable set `S`, if `f` vanishes at `ν̄` for every `ν ∈ S`,
so does `H_a H_{a+1} ⋯ H_{b-1} f` (`hProd n t a b`). -/
theorem VanishOn.hProd {q t : K} (hg : Generic q t) {S : (Fin (n + 1) → ℕ) → Prop}
    (hS : PermStable S) (a b : ℕ) {f : MvPolynomial (Fin (n + 1)) K} (hf : VanishOn q t S f) :
    VanishOn q t S (hProd n t a b f) :=
  hf.listProd hg hS _

/-- **Step 1.** If `¬ Contained μ λ` and `f` vanishes at `ρ̄` for every `ρ` with `|ρ| < |λ|` and
`¬ Contained μ ρ`, then `(Y_a f)(λ̄) = 0`. -/
theorem eval_Yop_eq_zero {q t : K} (hg : Generic q t) {mu lam : Fin (n + 1) → ℕ}
    {f : MvPolynomial (Fin (n + 1)) K}
    (hf : ∀ rho, size rho < size lam → ¬ Contained mu rho → eval (bar q t rho) f = 0)
    (hlam : ¬ Contained mu lam) (a : Fin (n + 1)) : eval (bar q t lam) (Yop q t n a f) = 0 := by
  have hU : PermStable fun rho : Fin (n + 1) → ℕ => size rho < size lam ∧ ¬ Contained mu rho :=
    fun rho σ h => ⟨by rw [size_comp_perm]; exact h.1, by rw [contained_comp_perm_iff]; exact h.2⟩
  have hV : PermStable fun nu : Fin (n + 1) → ℕ => InOrbit lam nu := fun nu σ h => h.comp_perm σ
  have h1 : VanishOn q t (fun rho => size rho < size lam ∧ ¬ Contained mu rho)
      (hProd n t 0 a f) :=
    VanishOn.hProd hg hU 0 a fun rho h => hf rho h.1 h.2
  have h2 : VanishOn q t (fun nu => InOrbit lam nu) (phi q t n (hProd n t 0 a f)) := by
    intro nu hnu
    rw [eval_phi_bar q t hg.q_ne_zero]
    split_ifs with h0
    · rfl
    · have hs := size_star h0
      have hsz := size_eq_of_inOrbit hnu
      have hst : ¬ Contained mu (star nu) := fun hc =>
        hlam ((contained_iff_of_inOrbit hnu).mp fun x => (hc x).trans (geCount_star_le nu x))
      rw [h1 (star nu) ⟨by omega, hst⟩, mul_zero]
  rw [Yop_apply]
  exact VanishOn.hProd hg hV a n h2 lam ⟨1, rfl⟩

/-- **Step 2.** If `(Y_a f)(λ̄) = 0`, then `(Ξ_a f)(λ̄) = λ̄_a^{-1} f(λ̄)`. -/
theorem eval_Xi_bar {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1)}
    (hY : eval (bar q t lam) (Yop q t n a f) = 0) :
    eval (bar q t lam) (Xi q t n a f) = (bar q t lam a)⁻¹ * eval (bar q t lam) f := by
  have h := congrArg (eval (bar q t lam)) (X_mul_Xi hg a f)
  rw [eval_mul, eval_X, map_add, hY, add_zero] at h
  rw [← h, inv_mul_cancel_left₀ (bar_ne_zero hg lam a)]

/-- For generic `q`, `t` and a partition `λ`: on Knop's space `𝒫_λ` (`orbitSpace`, the polynomials
of degree at most `|λ|` that vanish at `μ̄` for every `μ ∉ Wλ` with `|μ| ≤ |λ|`), `Σ_i Ξ_i` is
multiplication by `Σ_i λ̄_i^{-1}` (Knop, Corollary 3.8 for `p = e_1`). `KnopTopPart.lean` uses
this lemma too. -/
theorem sum_Xi_of_mem_orbitSpace' {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ}
    (hl : Antitone lam) {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ orbitSpace q t lam) :
    ∑ a, Xi q t n a f = (∑ a, (bar q t lam a)⁻¹) • f := by
  have key : ∀ a, Xi q t n a f = XiLin hg n a f := fun a => rfl
  simp only [key]
  rw [eq_sum_E_of_mem_orbitSpace hg hf]
  simp only [map_sum, map_smul, XiLin_apply, knop_q_alg_9603028v1_thm_3_6_xi_eigen hg, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun nu hnu => ?_
  have hs : sortC nu = lam := by
    rw [sortC_eq_of_inOrbit (mem_orbitFin.mp hnu), sortC_of_antitone hl]
  have hsum : ∑ a, (bar q t nu a)⁻¹ = ∑ a, (bar q t lam a)⁻¹ := by
    rw [bar_eq_bar_sortC q t nu, hs]
    exact Equiv.sum_comp (kPerm nu) (fun a => (bar q t lam a)⁻¹)
  rw [← Finset.sum_smul, ← Finset.mul_sum, hsum, mul_comm]

/-- **Step 3, extra vanishing for Knop's `P_μ`** (Knop §4, symmetric case). If the eigenvalues
`e_λ = Σ_a λ̄_a^{-1}` of the partitions `λ ≠ μ` differ from `e_μ`, then `P_μ(ν̄) = 0` for every
composition `ν` with `¬ Contained μ ν`. -/
theorem eval_P_eq_zero_of_not_contained {q t : K} (hg : Generic q t) {mu : Fin (n + 1) → ℕ}
    (hmu : Antitone mu)
    (hdist : ∀ lam : Fin (n + 1) → ℕ, Antitone lam → lam ≠ mu →
      ∑ a, (bar q t lam a)⁻¹ ≠ ∑ a, (bar q t mu a)⁻¹)
    (nu : Fin (n + 1) → ℕ) (hnu : ¬ Contained mu nu) : eval (bar q t nu) (P q t mu) = 0 := by
  suffices H : ∀ s, ∀ nu : Fin (n + 1) → ℕ, size nu = s → ¬ Contained mu nu →
      eval (bar q t nu) (P q t mu) = 0 from H _ nu rfl hnu
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro nu hs hnu
    rw [eval_bar_of_isSymmetric q t (isSymmetric_P hg mu)]
    have hl := antitone_sortC nu
    have hsl : size (sortC nu) = s := by rw [size_sortC, hs]
    have hcl : ¬ Contained mu (sortC nu) := fun h =>
      hnu ((contained_iff_of_inOrbit (inOrbit_sortC nu)).mpr h)
    have hne : sortC nu ≠ mu := fun h => hcl (by rw [h]; exact contained_refl mu)
    by_cases hsz : size (sortC nu) ≤ size mu
    · exact eval_P_eq_zero hg hl hsz hne
    · have hY : ∀ a, eval (bar q t (sortC nu)) (Yop q t n a (P q t mu)) = 0 :=
        eval_Yop_eq_zero hg (fun rho hrho hc => ih (size rho) (by omega) rho rfl hc) hcl
      have hsum := congrArg (eval (bar q t (sortC nu)))
        (sum_Xi_of_mem_orbitSpace' hg hmu (P_mem_orbitSpace hg mu))
      rw [map_sum, eval_smul'] at hsum
      simp only [eval_Xi_bar hg (hY _)] at hsum
      rw [← Finset.sum_mul] at hsum
      have h0 : ((∑ a, (bar q t (sortC nu) a)⁻¹) - ∑ a, (bar q t mu a)⁻¹) *
          eval (bar q t (sortC nu)) (P q t mu) = 0 := by
        rw [sub_mul, hsum, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hdist _ hl hne))

end VanishOn

/-! ## Distinct eigenvalues over `ℚ(q,t)` -/

section Eigen

/-- `Σ_a X_0^{M - λ_a} X_1^a`, so that `q^M Σ_a λ̄_a^{-1}` is its image in `ℚ(q,t)` for a
partition `λ` with parts at most `M`. -/
def eigenInvPoly {N : ℕ} (M : ℕ) (lam : Fin N → ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ a : Fin N, X 0 ^ (M - lam a) * X 1 ^ (a : ℕ)

theorem single_add_single_eq_iff' {x y x' y' : ℕ} :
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

theorem coeff_eigenInvPoly {N : ℕ} (M : ℕ) (lam : Fin N → ℕ) (i : Fin N) (x : ℕ) :
    coeff (Finsupp.single 0 x + Finsupp.single 1 (i : ℕ)) (eigenInvPoly M lam) =
      if M - lam i = x then 1 else 0 := by
  simp only [eigenInvPoly, coeff_sum, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp only [single_add_single_eq_iff', and_true]
  · intro j _ hji
    rw [if_neg]
    intro heq
    have h := (single_add_single_eq_iff'.1 heq).2
    exact hji (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem macQ_pow_mul_sum_bar_inv {N : ℕ} {M : ℕ} {lam : Fin N → ℕ} (hl : Antitone lam)
    (hM : ∀ a, lam a ≤ M) :
    macQ ^ M * ∑ a, (bar macQ macT lam a)⁻¹ =
      algebraMap (MvPolynomial (Fin 2) ℚ) QQt (eigenInvPoly M lam) := by
  rw [Finset.mul_sum, eigenInvPoly, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bar_of_antitone _ _ hl, map_mul, map_pow, map_pow]
  change _ = macQ ^ (M - lam a) * macT ^ (a : ℕ)
  have e : macQ ^ M = macQ ^ (M - lam a) * macQ ^ lam a := by
    rw [← pow_add, Nat.sub_add_cancel (hM a)]
  rw [mul_inv, ← zpow_neg, neg_neg, zpow_natCast, e, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ MacCongruence.ShiftedInterp.macQ_ne_zero)]

/-- Over `ℚ(q,t)`, `Σ_a λ̄_a^{-1} ≠ Σ_a μ̄_a^{-1}` for partitions `λ ≠ μ` with `N` parts. -/
theorem sum_bar_inv_ne {N : ℕ} {lam mu : Fin N → ℕ} (hl : Antitone lam) (hm : Antitone mu)
    (hne : lam ≠ mu) : ∑ a, (bar macQ macT lam a)⁻¹ ≠ ∑ a, (bar macQ macT mu a)⁻¹ := by
  intro h
  apply hne
  have hlM : ∀ a, lam a ≤ size lam + size mu := fun a => (le_size lam a).trans (Nat.le_add_right _ _)
  have hmM : ∀ a, mu a ≤ size lam + size mu := fun a => (le_size mu a).trans (Nat.le_add_left _ _)
  have hP : eigenInvPoly (size lam + size mu) lam = eigenInvPoly (size lam + size mu) mu := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    rw [← macQ_pow_mul_sum_bar_inv hl hlM, ← macQ_pow_mul_sum_bar_inv hm hmM, h]
  funext i
  have h1 := congrArg
    (coeff (Finsupp.single 0 (size lam + size mu - lam i) + Finsupp.single 1 (i : ℕ))) hP
  rw [coeff_eigenInvPoly, coeff_eigenInvPoly, if_pos rfl] at h1
  split_ifs at h1 with h2
  · have := hlM i
    have := hmM i
    omega
  · exact absurd h1 one_ne_zero

end Eigen

/-! ## Partitions and Young diagrams -/

/-- If `Contained (μ_0, …, μ_{N-1}) (λ_0, …, λ_{N-1})` and `ℓ(μ) ≤ N`, then `μ ⊆ λ`. -/
theorem le_of_contained_ydFun {N : ℕ} {mu lam : YoungDiagram} (hmu : mu.length ≤ N)
    (h : Contained (ydFun N mu) (ydFun N lam)) : mu ≤ lam := by
  rw [← YoungDiagram.cells_subset_iff]
  rintro ⟨i, j⟩ hc
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
  by_cases hi : i < N
  · exact lt_of_lt_of_le hc
      (le_of_contained (antitone_ydFun N mu) (antitone_ydFun N lam) h ⟨i, hi⟩)
  · rw [MacCongruence.rowLen_eq_zero_of_length_le (by omega)] at hc
    exact absurd hc (Nat.not_lt_zero _)

end KnopInterp

namespace MacCongruence

open KnopInterp SymFun

/-- **Extra vanishing** (Okounkov, *(Shifted) Macdonald polynomials: q-integral representation and
combinatorial formula*, Compositio Math. 1998, arXiv:q-alg/9605013v2, Proposition 4.6; Knop,
arXiv:q-alg/9603028v1, Theorems 4.4 and 4.5): `J#_μ(q^λ) = 0` unless `μ ⊆ λ`. Okounkov states it
for the shifted polynomial `P*_μ`, which is a nonzero scalar multiple of `J#_μ` (both have degree
`|μ|` and vanish at `q^λ` for `λ ≠ μ` with `|λ| ≤ |μ|`). Proved by the symmetric case of Knop's
§4, from the formalized Knop operators of `KnopInterp.lean` (Lemmas 2.1, 3.1, 3.5, Theorem 3.6 and
Corollary 3.8 for `e_1`). -/
theorem okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing {Js : YoungDiagram → SymFun QQt}
    (hJs : IsShiftedMacJ Js) {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    shiftedEval lam (Js μ) = 0 := by
  have hl : lam.length ≤ lam.length + μ.length + 1 := by omega
  have hm : μ.length ≤ lam.length + μ.length + 1 := by omega
  rw [← eval_knopPoint hl, toPoly_shiftedMacJ_eq_smul_P hJs μ hm, eval_smul', ← bar_ydFun,
    eval_P_eq_zero_of_not_contained generic_macQ_macT (antitone_ydFun _ μ)
      (fun nu hnu hne => sum_bar_inv_ne hnu (antitone_ydFun _ μ) hne) _
      (fun hc => h (le_of_contained_ydFun hm hc)), mul_zero]

/-- `d^λ_{μν} = 0` unless `μ ⊆ λ`. The proof evaluates `J#_μ J#_ν = Σ_ρ d^ρ_{μν} J#_ρ` at `q^κ`,
by induction on `|κ|` over the `κ` with `μ ⊄ κ`, with the extra vanishing. -/
theorem shiftedLR_eq_zero_of_not_le {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ ν lam : YoungDiagram} (h : ¬ μ ≤ lam) : d μ ν lam = 0 := by
  suffices H : ∀ n, ∀ κ : YoungDiagram, ¬ μ ≤ κ → κ.size = n → d μ ν κ = 0 from H _ lam h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ hκ hn
    by_cases hs : κ.size ≤ μ.size + ν.size
    · have e := congrArg (shiftedEval κ)
        (hd.expand μ ν (sizeLE (μ.size + ν.size)) fun _ => mem_sizeLE)
      rw [map_mul, okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing hJs hκ, zero_mul, map_sum,
        Finset.sum_eq_single κ] at e
      · rw [map_smul, hJs.diag, smul_eq_mul] at e
        exact (mul_eq_zero.mp e.symm).resolve_right (uFactor_mul_macNorm_ne_zero κ)
      · intro ρ _ hne
        rw [map_smul, smul_eq_mul]
        rcases le_or_gt κ.size ρ.size with hle | hlt
        · rw [hJs.vanish ρ κ (Ne.symm hne) hle, mul_zero]
        · by_cases hμρ : μ ≤ ρ
          · have hρκ : ¬ ρ ≤ κ := fun hρκ => hκ (le_trans hμρ hρκ)
            rw [okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing hJs hρκ, mul_zero]
          · rw [ih ρ.size (hn ▸ hlt) ρ hμρ rfl, zero_mul]
      · intro h'
        exact absurd (mem_sizeLE.mpr hs) h'
    · exact hd.support μ ν κ (by omega)

end MacCongruence
