import StanleyConj.ShiftedJackLaurent
import StanleyConj.KnopTopPart

/-!
# Laurent integrality by finite interpolation

Work in the ordinary monomial lattice in sufficiently many variables. Subtracting the
interpolant of the top degree at each step computes the inverse shift without dividing
the coefficients by Jack norms. The two published inputs are explicit hypotheses here.
The proof does not use the multiplication rule for Jack characters.
-/

open SymFun MvPolynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "V" => YoungDiagram → K
/-- Ordinary polynomials in the finite interpolation variables. -/
abbrev NodePoly (N : ℕ) := MvPolynomial (Fin N) K
local notation "A" => NodePoly

variable {P : YoungDiagram → SymFun K} {N : ℕ}

/-- Positive interpolation nodes in the variables `y = x + rδ`, with `r = 1/α`.
The index `i` starts at zero and `δ_i = N - 1 - i`. -/
def node (N : ℕ) (κ : YoungDiagram) (i : Fin N) : K :=
  (κ.rowLen i : K) + α⁻¹ * ((N - 1 - i.val : ℕ) : K)

/-- The finite-variable portion of Lassalle's shift theorem. Restrict a homogeneous
input to `N` variables in the stable range. Its shift is represented by a symmetric
polynomial with the prescribed top part, in the translated coordinates of `node`. -/
def HasShiftPolynomial (P : YoungDiagram → SymFun K) : Prop :=
  ∀ (N d : ℕ), 0 < N → d ≤ N → ∀ f : SymFun K, SymFun.IsHomogeneous f d →
    ∃ g : A N, g.IsSymmetric ∧ g.totalDegree ≤ d ∧
      homogeneousComponent d g = toPoly N f ∧
      ∀ κ : YoungDiagram, κ.length ≤ N → eval (node N κ) g = shift P f κ

/-- Naqvi–Sahi–Sergel's linear interpolation operator at positive nodes. Its ordinary
monomial coefficients are the bar coefficients evaluated at `1/α`, with the sign
from substituting negative variables on both sides. The symmetric characterization
specifies the action on homogeneous inputs by vanishing and top degree. -/
def HasBarOperator : Prop :=
  ∀ N : ℕ, 0 < N → ∃ L : A N →ₗ[K] A N,
    (∀ m k : Fin N →₀ ℕ, ∃ p : Polynomial ℕ,
      coeff k (L (monomial m 1)) =
        (-1 : K) ^ (m.degree + k.degree) * Polynomial.aeval (α⁻¹) p) ∧
    ∀ (d : ℕ) (f g : A N), f.IsSymmetric → f.IsHomogeneous d →
      g.IsSymmetric → g.totalDegree ≤ d → homogeneousComponent d g = f →
      (∀ κ : YoungDiagram, κ.length ≤ N → κ.size < d → eval (node N κ) g = 0) →
      L f = g

/-- The ordinary monomial lattice over the integer Laurent ring is a subring. -/
def lattice (N : ℕ) : Subring (A N) where
  carrier := {f | ∀ m, coeff m f ∈ laurent}
  zero_mem' m := by simp
  one_mem' m := by rw [coeff_one]; split <;> simp
  add_mem' hf hg m := by rw [coeff_add]; exact laurent.add_mem (hf m) (hg m)
  neg_mem' hf m := by rw [coeff_neg]; exact laurent.neg_mem (hf m)
  mul_mem' hf hg m := by
    rw [coeff_mul]
    exact laurent.sum_mem fun ij _ => laurent.mul_mem (hf ij.1) (hg ij.2)

/-- Specializing the integral power-sum expansion of `J_μ` gives an integral polynomial
in the ordinary variables, for any number of variables. -/
theorem jack_toPoly_mem (hP : IsJackP α P) (μ : YoungDiagram) (N : ℕ) :
    toPoly N (jackJ α P μ) ∈ lattice N := by
  have hx (i : Fin N) : (X i : A N) ∈ lattice N := by
    intro m
    rw [coeff_X]
    split <;> simp
  rw [toPoly, aeval_def, eval₂_eq]
  refine (lattice N).sum_mem fun m _ => (lattice N).mul_mem ?_
    ((lattice N).prod_mem fun i _ => (lattice N).pow_mem
      ((lattice N).sum_mem fun j _ => (lattice N).pow_mem (hx j) _) _)
  rw [MvPolynomial.algebraMap_eq]
  intro k
  rw [coeff_C]
  split
  · exact integerPolys_le_laurent (jack_coeff_mem hP μ m)
  · exact zero_mem _

/-- An interpolation node has Laurent coordinates. Evaluating an integral polynomial
there gives an element of the same Laurent ring. -/
theorem eval_mem {g : A N} (hg : g ∈ lattice N) (κ : YoungDiagram) :
    eval (node N κ) g ∈ laurent := by
  rw [eval_eq]
  exact laurent.sum_mem fun m _ => laurent.mul_mem (hg m)
    (laurent.prod_mem fun i _ => laurent.pow_mem
      (laurent.add_mem (natCast_mem _ _) (laurent.mul_mem inv_alpha_mem (natCast_mem _ _))) _)

/-- The unsigned bar coefficients are polynomials in `1/α` with natural coefficients. -/
theorem bar_eval_mem (p : Polynomial ℕ) : Polynomial.aeval (α⁻¹) p ∈ laurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact laurent.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact laurent.mul_mem (by simp) (laurent.pow_mem inv_alpha_mem n)

/-- Extend integrality on the monomials to arbitrary polynomials over the Laurent ring. -/
theorem bar_linear_mem {L : A N →ₗ[K] A N}
    (hl : ∀ m k : Fin N →₀ ℕ, ∃ p : Polynomial ℕ,
      coeff k (L (monomial m 1)) =
        (-1 : K) ^ (m.degree + k.degree) * Polynomial.aeval (α⁻¹) p)
    {f : A N} (hf : f ∈ lattice N) : L f ∈ lattice N := by
  have he : f = ∑ m ∈ f.support, coeff m f • monomial m (1 : K) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [he, map_sum]
  refine (lattice N).sum_mem fun m _ => ?_
  intro k
  obtain ⟨p, hp⟩ := hl m k
  rw [map_smul, coeff_smul, smul_eq_mul, hp]
  exact laurent.mul_mem (hf m) (laurent.mul_mem (laurent.pow_mem
    (laurent.neg_mem (one_mem _)) _) (bar_eval_mem p))

/-- A homogeneous input with Laurent ordinary monomial coefficients admits a shifted
interpolant with Laurent coefficients. Lassalle gives a polynomial realizing the
character values, and interpolation identifies it with the image under the bar operator. -/
theorem integral_lift (hs : HasShiftPolynomial P) (hb : HasBarOperator)
    (hn : 0 < N) {d : ℕ} (hd : d ≤ N) {f : SymFun K} (hf : SymFun.IsHomogeneous f d)
    (hi : toPoly N f ∈ lattice N) :
    ∃ g : A N, g ∈ lattice N ∧ g.IsSymmetric ∧ g.totalDegree ≤ d ∧
      homogeneousComponent d g = toPoly N f ∧
      ∀ κ : YoungDiagram, κ.length ≤ N → eval (node N κ) g = shift P f κ := by
  obtain ⟨g, hg, hdeg, ht, he⟩ := hs N d hn hd f hf
  obtain ⟨L, hl, hu⟩ := hb N hn
  refine ⟨g, ?_, hg, hdeg, ht, he⟩
  have hLg := hu d _ g (toPoly_isSymmetric N f) (isHomogeneous_toPoly N hf) hg hdeg ht
    (fun κ hk hlt => (he κ hk).trans (shift_below P hf hlt))
  rw [← hLg]
  exact bar_linear_mem hl hi

/-- A function zero through size `n` still vanishes there after the smaller layers
have been removed. Only those values are needed to compute a coefficient. -/
theorem project_zero (P : YoungDiagram → SymFun K) {lam : YoungDiagram}
    {F : V} (hz : ∀ κ : YoungDiagram, κ.size ≤ lam.size → F κ = 0) :
    project P lam F = 0 := by
  have h (n : ℕ) (hn : n ≤ lam.size) : residual P n F = F := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [residual, LinearMap.comp_apply, ih (by omega), LinearMap.sub_apply, LinearMap.id_apply]
      suffices layer P n F = 0 by rw [this, sub_zero]
      rw [layer, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun κ hk => ?_
      have he := MacCongruence.mem_sizeEq.mp hk
      simp [hz κ (by omega)]
  simp [project, h lam.size le_rfl, hz lam le_rfl]

/-- Subtracting a lift of the highest homogeneous component strictly lowers the
degree bound on the support, including in degree zero where the remainder is zero. -/
theorem support_sub_lift {d : ℕ} {f g : A N}
    (hf : ∀ m ∈ f.support, Finsupp.degree m < d + 1)
    (hg : g.totalDegree ≤ d) (ht : homogeneousComponent d g = homogeneousComponent d f) :
    ∀ m ∈ (f - g).support, Finsupp.degree m < d := by
  intro m hm
  rw [mem_support_iff, coeff_sub, sub_ne_zero] at hm
  by_contra! h
  rcases h.eq_or_lt with he | hl
  · have he' := congrArg (coeff m) ht
    simp only [coeff_homogeneousComponent, if_pos he.symm] at he'
    exact hm he'.symm
  · have h1 : coeff m f = 0 := by
      by_contra hne
      exact (Nat.not_lt.mpr hl) (hf m (mem_support_iff.mpr hne))
    have h2 : coeff m g = 0 := by
      by_contra hne
      apply (not_le.mpr hl)
      exact (le_totalDegree (mem_support_iff.mpr hne)).trans hg
    exact hm (h1.trans h2.symm)

/-- The inverse shift and projection on a finite monomial lattice. At each degree
subtract the integral interpolant of the top part. The projection kills it unless
that degree is the output size. In particular, all higher coefficients vanish. -/
theorem project_integral (hP : IsJackP α P) (hs : HasShiftPolynomial P)
    (hb : HasBarOperator) (hn : 0 < N) {lam : YoungDiagram} (hl : lam.size ≤ N)
    (b : ℕ) (hbound : b ≤ N + 1) {F : V} {g : A N} (hi : g ∈ lattice N)
    (hg : g.IsSymmetric) (hd : ∀ m ∈ g.support, Finsupp.degree m < b)
    (hv : ∀ κ : YoungDiagram, κ.size ≤ lam.size → eval (node N κ) g = F κ) :
    project P lam F ∈ laurent ∧ (b ≤ lam.size → project P lam F = 0) := by
  induction b generalizing F g with
  | zero =>
    have hzero : g = 0 := by
      ext m
      by_contra hne
      rw [coeff_zero] at hne
      exact Nat.not_lt_zero _ (hd m (mem_support_iff.mpr hne))
    have hz : project P lam F = 0 :=
      project_zero P fun κ hk => by rw [← hv κ hk, hzero, map_zero]
    simp [hz]
  | succ d ih =>
    have ht := KnopTopPart.isSymmetric_homogeneousComponent hg d
    obtain ⟨f, hf, he⟩ := exists_homogeneous_toPoly_eq ht
      (homogeneousComponent_isHomogeneous d g)
    have hh : toPoly N f ∈ lattice N := by
      rw [he]
      intro m
      rw [coeff_homogeneousComponent]
      split
      · exact hi m
      · exact zero_mem _
    obtain ⟨q, hq, hsym, hdeg, htop, hval⟩ :=
      integral_lift hs hb hn (by omega) hf hh
    have hr := ih (by omega) (F := F - shift P f) ((lattice N).sub_mem hi hq)
      (hg.sub hsym) (support_sub_lift hd hdeg (htop.trans he)) (fun κ hk => by
        rw [map_sub, hv κ hk, hval κ (κ.length_le_size.trans (hk.trans hl)), Pi.sub_apply])
    have proj := project_shift hP lam hf
    have heq : project P lam F = project P lam (F - shift P f) + project P lam (shift P f) :=
      by rw [map_sub, sub_add_cancel]
    rw [heq, proj]
    constructor
    · refine laurent.add_mem hr.1 ?_
      split
      · rw [← hval lam (lam.length_le_size.trans hl)]
        exact laurent.mul_mem (laurent.pow_mem (integerPolys_le_laurent alpha_mem) _)
          (eval_mem hq lam)
      · exact zero_mem _
    · intro hlt
      rw [hr.2 (by omega), if_neg (by omega), add_zero]

/-- Apply the finite lattice argument to the two shifted Jack inputs in a common rank.
The rank is large enough to include both the full product degree and the output. -/
theorem pairing_integral_and_support (hP : IsJackP α P) (hs : HasShiftPolynomial P)
    (hb : HasBarOperator) (μ ν lam : YoungDiagram) :
    pairing P μ ν lam ∈ laurent ∧ (μ.size + ν.size < lam.size → pairing P μ ν lam = 0) := by
  let n := μ.size + ν.size + lam.size + 1
  have hn : 0 < n := by unfold n; omega
  have lift (σ : YoungDiagram) (he : σ.size ≤ n) :=
    integral_lift hs hb hn he
      (show SymFun.IsHomogeneous (jackJ α P σ) σ.size from isHomogeneous_smul (hP.homogeneous σ) _)
      (jack_toPoly_mem hP σ n)
  obtain ⟨f, hf, hfs, hfd, _, hfv⟩ := lift μ (by unfold n; omega)
  obtain ⟨g, hg, hgs, hgd, _, hgv⟩ := lift ν (by unfold n; omega)
  refine project_integral hP hs hb hn (lam := lam) (by unfold n; omega)
    (μ.size + ν.size + 1) (by unfold n; omega) (F := shiftedJ P μ * shiftedJ P ν)
    ((lattice n).mul_mem hf hg) (hfs.mul hgs) ?_ ?_
  · intro m hm
    exact Nat.lt_succ_of_le ((le_totalDegree hm).trans
      ((totalDegree_mul f g).trans (Nat.add_le_add hfd hgd)))
  · intro κ hk
    have hlen := κ.length_le_size.trans (show κ.size ≤ n by unfold n; omega)
    rw [map_mul, hfv κ hlen, hgv κ hlen]
    rfl

/-- Laurent integrality by integral interpolation and degree projection, for every triple. -/
theorem pairing_laurent_of_interpolation (hP : IsJackP α P) (hs : HasShiftPolynomial P)
    (hb : HasBarOperator) (μ ν lam : YoungDiagram) : pairing P μ ν lam ∈ laurent :=
  (pairing_integral_and_support hP hs hb μ ν lam).1

end ShiftedJack
