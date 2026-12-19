import StanleyConj.UnionMacWeyl
import StanleyConj.MacCongruenceMain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Pivot congruences for the Macdonald coefficient and the relative cone

The shifted LR congruences apply to the ordinary Macdonald coefficient in top degree.
Claim K then gives the congruences for the relative cone K-polynomials with the
signed monomial normalization of the union-correspondence note.
-/

open MvPolynomial SymFun

namespace MacCongruence

noncomputable section

private abbrev top (n : ℕ) :=
  weightedHomogeneousComponent (R := QQt) (fun k : ℕ+ => (k : ℕ)) n

private theorem top_mul {f g : SymFun QQt} {a b : ℕ} (hf : DegLE f a) (hg : DegLE g b) :
    top (a + b) (f * g) = top a f * top b g := by
  ext ρ
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hρ
  · rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ huv
    have huv' : u + v = ρ := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    simp only [coeff_weightedHomogeneousComponent, weight_eq_size]
    by_cases hu : coeff u f = 0
    · simp [hu]
    by_cases hv : coeff v g = 0
    · simp [hv]
    have hsum : PowType.size u + PowType.size v = a + b := by
      rw [weight_eq_size, ← huv', ShiftedInterp.powType_size_add] at hρ
      exact hρ
    have h1 := hf u hu
    have h2 := hg v hv
    rw [if_pos (show PowType.size u = a by omega), if_pos (show PowType.size v = b by omega)]
  · exact ((weightedHomogeneousComponent_isWeightedHomogeneous a f).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous b g)).coeff_eq_zero ρ hρ |>.symm

/-- In top degree the shifted normalized LR coefficient is the ordinary Macdonald coefficient. -/
theorem gShifted_eq_macPair {P Js : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size) :
    gShifted d μ ν lam = macPair macQ macT P μ ν lam := by
  classical
  let n := μ.size + ν.size
  let S := (ShiftedInterp.ydSet_finite n).toFinset
  have hS κ : κ ∈ S ↔ κ.size ≤ n := Set.Finite.mem_toFinset _
  have he := congrArg (top n) (hd.expand μ ν S hS)
  have htop κ := bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part hP hJs κ
  rw [top_mul (hJs.deg μ) (hJs.deg ν), htop μ, htop ν, map_sum] at he
  have hcomponent κ (hκ : κ ∈ S) :
      top n (d μ ν κ • Js κ) =
        if κ.size = n then d μ ν κ • macJ macQ macT P κ else 0 := by
    rw [map_smul]
    split_ifs with h
    · rw [← h, htop]
    · have hz : top n (Js κ) = 0 := by
        apply weightedHomogeneousComponent_eq_zero'
        intro ρ hρ hw
        have hdeg := hJs.deg κ ρ (mem_support_iff.mp hρ)
        rw [weight_eq_size] at hw
        have := (hS κ).mp hκ
        omega
      rw [hz, smul_zero]
  rw [Finset.sum_congr rfl hcomponent, ← Finset.sum_filter] at he
  have he' := congrArg (fun f => (jBasis hP).repr f lam) he
  have hj (κ : YoungDiagram) : (jBasis hP).repr (macJ macQ macT P κ) =
      Finsupp.single κ 1 := by
    rw [← jBasis_apply hP, Module.Basis.repr_self]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, hj] at he'
  have hrepr : (jBasis hP).repr (macJ macQ macT P μ * macJ macQ macT P ν) lam = d μ ν lam := by
    rw [Finset.sum_eq_single lam] at he'
    · simpa using he'
    · intro κ _ hκ
      simp [Ne.symm hκ]
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨(hS lam).mpr hs.le, hs⟩)).elim
  have hpair : macPair macQ macT P μ ν lam =
      macForm macQ macT (macJ macQ macT P lam) (macJ macQ macT P μ * macJ macQ macT P ν) :=
    diagForm_comm _ _ _
  rw [gShifted, hpair, macForm_macJ_eq_repr hP,
    macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula
      macdonald1995_vi_eq_6_19_norm_formula_holds hP, hrepr]
  exact mul_comm _ _

/-- A pivot of a size-matched triple changes one partition, in one of the three positions. -/
inductive TriplePivot (μ ν lam : YoungDiagram) : YoungDiagram → YoungDiagram →
    YoungDiagram → QQt → Prop where
  | left {μ' a b} (h : PivotMove μ μ' a b) : TriplePivot μ ν lam μ' ν lam (pivotHook μ a b)
  | right {ν' a b} (h : PivotMove ν ν' a b) : TriplePivot μ ν lam μ ν' lam (pivotHook ν a b)
  | out {lam' a b} (h : PivotMove lam lam' a b) : TriplePivot μ ν lam μ ν lam' (pivotHook lam a b)

/-- A pivot in either input or the output preserves the equality between the output
size and the sum of the input sizes. -/
theorem TriplePivot.size_eq {μ ν lam μ' ν' lam' : YoungDiagram} {h : QQt}
    (hp : TriplePivot μ ν lam μ' ν' lam' h) (hs : lam.size = μ.size + ν.size) :
    lam'.size = μ'.size + ν'.size := by
  cases hp <;> rename_i e <;> simpa only [size_pivot e] using hs

/-- Mickler's pivot congruences for the ordinary Macdonald coefficients. -/
theorem macPair_pivot {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ ν lam μ' ν' lam' : YoungDiagram} {h : QQt}
    (hp : TriplePivot μ ν lam μ' ν' lam' h) (hs : lam.size = μ.size + ν.size) :
    LaurentCong h (tNorm μ ν lam * macPair macQ macT P μ ν lam)
      (tNorm μ' ν' lam' * macPair macQ macT P μ' ν' lam') := by
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  rw [← gShifted_eq_macPair hP hJs hd hs, ← gShifted_eq_macPair hP hJs hd (hp.size_eq hs)]
  cases hp with
  | left e => exact mickler_2606_17822v3_thm_2_pivot_congruence_mu hP hJs hd e
  | right e => exact mickler_2606_17822v3_thm_2_pivot_congruence_nu hP hJs hd e
  | out e => exact mickler_2606_17822v3_thm_2_pivot_congruence_lambda hP hJs hd e

end

end MacCongruence

namespace UnionCorr

open MacCongruence

noncomputable section

/-- The cone restriction with the signed monomial of Claim K and the pivot normalization.
This is the function `t^(-n(T)) Γ_T` of the union-correspondence note. -/
def wallConeK (μ ν lam : YoungDiagram) : QQt :=
  tNorm μ ν lam * (macClaimKFactor μ ν lam * corrRestrK μ ν lam)

/-- For a size-matched triple, Claim K identifies the signed, pivot-normalized cone
restriction with the Macdonald coefficient multiplied by `tNorm`. -/
theorem wallConeK_eq_macPair (hK : UnionMacAll)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size) :
    wallConeK μ ν lam = tNorm μ ν lam * macPair macQ macT P μ ν lam := by
  rw [wallConeK, ← normalizedMacPair_eq_corrRestrK hK hP hs, normalizedMacPair]
  rw [mul_comm (macClaimKFactor μ ν lam), div_mul_cancel₀ _ (macClaimKFactor_ne_zero μ ν lam)]

/-- The relative cone K-polynomials satisfy the pivot congruences over the rational
Laurent ring, with the precise normalization of `wallConeK`. This is the algebraic route,
conditional on Claim K, not an equivariant-geometry proof of integral divisibility. -/
theorem wallConeK_pivot (hK : UnionMacAll)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ ν lam μ' ν' lam' : YoungDiagram} {h : QQt} (hp : TriplePivot μ ν lam μ' ν' lam' h)
    (hs : lam.size = μ.size + ν.size) :
    LaurentCong h (wallConeK μ ν lam) (wallConeK μ' ν' lam') := by
  rw [wallConeK_eq_macPair hK hP hs, wallConeK_eq_macPair hK hP (hp.size_eq hs)]
  exact macPair_pivot hP hp hs

section GeometricEdge

/-- Integral Laurent forms in the two torus characters. -/
abbrev TorusLaurent := AddMonoidAlgebra ℤ (ℤ × ℤ)

/-- The two restrictions of an equivariant class on a projective line, expressed in the
basis `1` and the tautological line bundle. In the cone convention the character `w` has
already been inverted from the convention for the structure sheaf. -/
def lineRestrictions (w : ℤ × ℤ) (a b : TorusLaurent) : TorusLaurent × TorusLaurent :=
  (a + AddMonoidAlgebra.single w 1 * b, a + b)

/-- The integral projective-line edge congruence. Its geometric input is the common
two-term description of the restrictions, not Claim K. -/
theorem lineRestrictions_sub (w : ℤ × ℤ) (a b : TorusLaurent) :
    (lineRestrictions w a b).1 - (lineRestrictions w a b).2 =
      (1 - AddMonoidAlgebra.single w 1) * (-b) := by
  simp only [lineRestrictions]
  ring

/-- The integral wall criterion for cone numerators in the relative ambient charts.
To apply it to a pivot, the Laurent forms must be the endpoints of the class on the
equivariant projective line. For a pivot with exponents `A,B`, use `w = (A,-B)` in `u,v`. -/
theorem torusLaurent_dvd_of_edge {w : ℤ × ℤ} {K K' : TorusLaurent}
    (h : ∃ a b, (K, K') = lineRestrictions w a b) :
    (1 - AddMonoidAlgebra.single w 1) ∣ K - K' := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨-b, ?_⟩
  change (K, K').1 - (K, K').2 = _
  rw [h, lineRestrictions_sub]

/-- Specialization `u = q`, `v = t⁻¹` of integral torus Laurent polynomials. -/
def specializeTorusLaurent : TorusLaurent →ₐ[ℤ] laurentQt :=
  AddMonoidAlgebra.lift ℤ laurentQt _ {
    toFun := fun w => ⟨macQ ^ w.toAdd.1 * macT ^ (-w.toAdd.2),
      mul_mem (macQ_zpow_mem _) (macT_zpow_mem _)⟩
    map_one' := by ext; simp
    map_mul' := fun a b => by
      apply Subtype.ext
      change macQ ^ (a.toAdd.1 + b.toAdd.1) * macT ^ (-(a.toAdd.2 + b.toAdd.2)) =
        (macQ ^ a.toAdd.1 * macT ^ (-a.toAdd.2)) * (macQ ^ b.toAdd.1 * macT ^ (-b.toAdd.2))
      rw [neg_add, zpow_add₀ macQ_ne_zero, zpow_add₀ macT_ne_zero]
      ring }

/-- The torus monomial of weight `(a, b)` specializes to `q^a * t^(-b)` in the
Macdonald parameters. -/
theorem specializeTorusLaurent_single (w : ℤ × ℤ) :
    (specializeTorusLaurent (AddMonoidAlgebra.single w 1) : QQt) =
      macQ ^ w.1 * macT ^ (-w.2) := by
  unfold specializeTorusLaurent
  rw [AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  rfl

/-- The specialization of the integral edge congruence in the Macdonald Laurent ring. -/
theorem laurentCong_of_edge {A B : ℕ} {K K' : TorusLaurent}
    (h : ∃ a b, (K, K') = lineRestrictions ((A : ℤ), -(B : ℤ)) a b) :
    LaurentCong (1 - macQ ^ A * macT ^ B)
      (specializeTorusLaurent K : QQt) (specializeTorusLaurent K' : QQt) := by
  obtain ⟨d, hd⟩ := torusLaurent_dvd_of_edge h
  have he := congrArg (fun x => (specializeTorusLaurent x : QQt)) hd
  simp only [map_sub, map_mul, map_one, Subalgebra.coe_sub, Subalgebra.coe_mul,
    Subalgebra.coe_one, specializeTorusLaurent_single, neg_neg, zpow_natCast] at he
  exact ⟨_, (specializeTorusLaurent d).property, he⟩

end GeometricEdge

/-- The determinant factor at a partition fixed point. -/
def detLineFactor (κ : YoungDiagram) : QQt :=
  macQ ^ nPart κ.transpose * macT ^ (-(nPart κ : ℤ))

/-- The determinant character at a partition belongs to the rational Laurent
polynomial ring in `q` and `t`. -/
theorem detLineFactor_mem (κ : YoungDiagram) : detLineFactor κ ∈ laurentQt :=
  mul_mem (macQ_pow_mem _) (macT_zpow_mem _)

/-- The determinant characters at the two partitions of a pivot are congruent modulo
their shared Macdonald hook in the rational Laurent polynomial ring. -/
theorem detLineFactor_pivot {κ κ' : YoungDiagram} {a b : ℕ} (hp : PivotMove κ κ' a b) :
    LaurentCong (pivotHook κ a b) (detLineFactor κ') (detLineFactor κ) := by
  refine ⟨detLineFactor κ', detLineFactor_mem _, ?_⟩
  have e : detLineFactor κ = (macQ ^ pivotA κ a b * macT ^ (b - a)) * detLineFactor κ' := by
    unfold detLineFactor
    rw [← mickler_2606_17822v3_lem_7_n_conjugate_pivot hp,
      mickler_2606_17822v3_lem_7_n_pivot hp, pow_add, Nat.cast_add,
      neg_add, zpow_add₀ macT_ne_zero]
    have ht : macT ^ (b - a) * macT ^ (-((b - a : ℕ) : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ macT_ne_zero)]
    linear_combination -(macQ ^ nPart κ'.transpose * macQ ^ pivotA κ a b *
      macT ^ (-(nPart κ : ℤ))) * ht
  rw [e, pivotHook]
  ring

/-- The monomial of Claim K after the pivot normalization, written as the product of
the two determinant characters and `(-t)^|λ|`. -/
theorem wallFactor_eq (μ ν lam : YoungDiagram) :
    tNorm μ ν lam * macClaimKFactor μ ν lam =
      (-macT) ^ lam.size * detLineFactor μ * detLineFactor ν := by
  unfold tNorm macClaimKFactor macMono detLineFactor
  simp only [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, sum_arm_eq_nPart_transpose, sum_leg_eq_nPart]
  rw [show lam.cells.card = lam.size from rfl]
  rw [neg_pow, pow_add macT]
  simp only [Nat.cast_add, neg_add, zpow_add₀ macT_ne_zero]
  have ht : macT ^ (-(nPart lam : ℤ)) * macT ^ nPart lam = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ macT_ne_zero)]
  linear_combination
    ((-1)^lam.size * macT ^ lam.size * macQ ^ nPart μ.transpose * macQ ^ nPart ν.transpose *
      macT ^ (-(nPart μ : ℤ)) * macT ^ (-(nPart ν : ℤ))) * ht

private theorem wallFactor_pivot {μ ν lam μ' ν' lam' : YoungDiagram} {h : QQt}
    (hp : TriplePivot μ ν lam μ' ν' lam' h) :
    LaurentCong h (tNorm μ ν lam * macClaimKFactor μ ν lam)
      (tNorm μ' ν' lam' * macClaimKFactor μ' ν' lam') := by
  have hf (N : ℕ) : (-macT) ^ N ∈ laurentQt := pow_mem (neg_mem macT_mem) _
  rw [wallFactor_eq, wallFactor_eq]
  cases hp with
  | left e =>
    simpa only [mul_right_comm ((-macT) ^ lam.size) (detLineFactor ν)] using
      (detLineFactor_pivot e).symm.mul_left (mul_mem (hf lam.size) (detLineFactor_mem ν))
  | right e =>
    exact (detLineFactor_pivot e).symm.mul_left (mul_mem (hf _) (detLineFactor_mem _))
  | out e =>
    rw [size_pivot e]
    exact LaurentCong.refl _ _

/-- The geometric route to the normalized pivot congruence, without Claim K.
Here `K,K'` are the integral Laurent forms of the relative cone numerators and the
two given equalities identify their normalizations with `corrRestrK`.
The remaining geometric input is that the two restrictions on the pivot line have
the form `lineRestrictions`.

On paper this input is the proof of Theorem `thm:congruences`(ii) in the appendix
"Pivot congruences for the tangent cones" of `union_correspondence_note.tex`
(7 December 2026). It restricts the class of `𝒪_𝔏` to the equivariant projective line
of the pivot, which joins `I_T` and `I_{T'}`. Lemma `lem:edge` of that appendix gives the
two-term form of the restrictions to the ends. The K-theoretic statement (C4) of the note
identifies these restrictions with the cone numerators. Lean proves this identification at a
matching triple with nonempty inputs as `UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`,
which says that the alternating Tor character of the union at `I_T` is `corrRestrK`, with
Haiman's Theorem 1 as admitted input. The equality of the restriction to a point of the
smooth `H_{|μ|} × H_{|ν|} × H_{|λ|}` with this Tor character is standard and is not
formalized, and neither are the projective line and Thomason's resolution theorem, which the
proof uses to define the class of `𝒪_𝔏`. No published proof of the K-theoretic (C4) at these
points was found. W. Graham and V. Kreiman, *Excited Young diagrams, equivariant K-theory, and
Schubert varieties*, arXiv:1302.3009v2, Proposition 2.1, prove it at attractive fixed points,
where the tangent weights lie in an open half-plane. The point `I_T` is not attractive when
`μ = (2)` and `ν = (1,1)`: the factors of `eulerK μ` and `eulerK ν` include `1 - q t` and
`1 - q⁻¹ t⁻¹`, so the tangent weights at `I_T` include a character and its inverse. -/
theorem wallConeK_pivot_of_edge {μ ν lam μ' ν' lam' : YoungDiagram} {h : QQt}
    (hp : TriplePivot μ ν lam μ' ν' lam' h) {K K' : TorusLaurent}
    (hK : corrRestrK μ ν lam = (specializeTorusLaurent K : QQt))
    (hK' : corrRestrK μ' ν' lam' = (specializeTorusLaurent K' : QQt))
    (hedge : ∃ (A B : ℕ) (a b : TorusLaurent), h = 1 - macQ ^ A * macT ^ B ∧
      (K, K') = lineRestrictions ((A : ℤ), -(B : ℤ)) a b) :
    LaurentCong h (wallConeK μ ν lam) (wallConeK μ' ν' lam') := by
  have hf : tNorm μ ν lam * macClaimKFactor μ ν lam ∈ laurentQt := by
    rw [wallFactor_eq]
    exact mul_mem (mul_mem (pow_mem (neg_mem macT_mem) _) (detLineFactor_mem _))
      (detLineFactor_mem _)
  obtain ⟨A, B, a, b, rfl, he⟩ := hedge
  simpa only [wallConeK, hK, hK', mul_assoc] using
    (wallFactor_pivot hp).mul (laurentCong_of_edge (A := A) (B := B) ⟨a, b, he⟩)
      hf (specializeTorusLaurent K').property

/-- Transfer a linear restriction congruence, including one modulo a higher wall power,
from the geometric fixed-point values to the normalized coefficient family. -/
theorem macPair_wall_sum_of_restrictions (hK : UnionMacAll)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {ι : Type*} (S : Finset ι) (μ ν lam : ι → YoungDiagram)
    (hs : ∀ i ∈ S, (lam i).size = (μ i).size + (ν i).size)
    (c : ι → QQt) (h : QQt) (k : ℕ)
    (hc : LaurentCong (h ^ k) (∑ i ∈ S, c i * wallConeK (μ i) (ν i) (lam i)) 0) :
    LaurentCong (h ^ k)
      (∑ i ∈ S, c i * (tNorm (μ i) (ν i) (lam i) * macPair macQ macT P (μ i) (ν i) (lam i))) 0 := by
  have e := Finset.sum_congr (s₁ := S) rfl fun i hi =>
    congrArg (c i * ·) (wallConeK_eq_macPair hK hP (hs i hi))
  rwa [e] at hc

/-- The generator of a wall `(A,L,d)` in the higher-congruence theorem. For the geometric
theorem, `A,L` are positive coprime integers and `d` is positive. -/
def cyclotomicWall (A L d : ℕ) : QQt :=
  (Polynomial.cyclotomic d ℚ).eval₂ (algebraMap ℚ QQt) (macQ ^ A * macT ^ L)

/-- Transfer the product-fixed-component congruence of `union_correspondence_note.tex`,
Corollary `cor:higher` (build of 7 December 2026). Here `c i` is the value of the weighted
polynomial divided by the residual Euler factor at fixed point `i`. The geometric
restriction congruence is a hypothesis. -/
theorem macPair_cyclotomic_wall_of_restrictions (hK : UnionMacAll)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {ι : Type*} (S : Finset ι) (μ ν lam : ι → YoungDiagram)
    (hs : ∀ i ∈ S, (lam i).size = (μ i).size + (ν i).size)
    (A L d dim j : ℕ) (c : ι → QQt)
    (hc : LaurentCong (cyclotomicWall A L d ^ (dim - j))
      (∑ i ∈ S, c i * wallConeK (μ i) (ν i) (lam i)) 0) :
    LaurentCong (cyclotomicWall A L d ^ (dim - j))
      (∑ i ∈ S, c i * (tNorm (μ i) (ν i) (lam i) * macPair macQ macT P (μ i) (ν i) (lam i))) 0 :=
  macPair_wall_sum_of_restrictions hK hP S μ ν lam hs c _ _ hc

end

end UnionCorr
