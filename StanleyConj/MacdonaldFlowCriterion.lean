import StanleyConj.MacdonaldFlowRouting
import StanleyConj.MacdonaldExists

/-!
# The flow resolution criterion

This module proves that, for each triple T = (μ, ν; λ), the flow resolution
property (`MacdonaldFlow.Cone.HasFlowResolution`) holds if and only if two
conditions hold (`MacdonaldFlow.Cone.hasFlowResolution_iff_integralFibres`):

* `MacdonaldFlow.Cone.ResolvedAmbient`: some presentation of the tangent cone
  TC_T satisfies 𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T) for every Macdonald family and has
  a finite graded free resolution;
* `MacdonaldFlow.Cone.IntegralFibres`: for every Macdonald family and every fibre
  of the flow polytope, the fibre sum is the image of an integral Laurent
  polynomial in two variables under q ↦ q, u ↦ t⁻¹.

The equivalence uses no support hypothesis and gives no minimal resolution.
`MacdonaldFlow.Cone.flowResolutionConjecture_iff_integralFibres` restates
`MacdonaldFlow.Cone.FlowResolutionConjecture` as the two conditions for
every triple with nonempty inputs and Schur support.
This module completes the reduction begun in `MacdonaldFlowRouting` and
`MacdonaldFlowReduction`.

## Notation

* 𝒩_s(T) is the cleared numerator and m_μ := q^{a(μ)} t^{|μ|(|μ|+1)/2}
  (`MacdonaldFlow.coneMonomial`), where a(μ) is the sum of the arm lengths of the
  cells of μ.
* An integral Laurent polynomial is an element of ℤ[ℤ × ℤ]
  (`UnionCorr.TorusLaurent`), specialized to q^a t^{−b} on the basis element
  (a, b) by `UnionCorr.specializeTorusLaurent`.
* The alternating character of a multiset M of pairs (homological degree,
  weight) (`MacdonaldFlow.Cone.alternatingCharacter M`) and the character
  (−1)^i q^a u^b of one pair (i, γ) (`MacdonaldFlow.Cone.character`) are as in
  `MacdonaldFlowReduction` and `MacdonaldFlowRouting`.

## Main results

* `MacdonaldFlow.Cone.exists_alternatingCharacter`: every integral Laurent polynomial is the
  alternating character of a finite multiset of pairs.
* `MacdonaldFlow.Cone.IntegralFibres.fibreExpansion`: integral fibre sums imply
  the fibre expansion condition (`MacdonaldFlow.Cone.FibreExpansion`). The fibre
  sum divided by m_μ and by the character of the direct mask depends only on the
  through margins (`MacdonaldFlow.Cone.fibreSum_eq_routingSum`).
* `MacdonaldFlow.Cone.hasFlowResolution_iff_integralFibres` and
  `MacdonaldFlow.Cone.flowResolutionConjecture_iff_integralFibres`: the
  equivalence for one triple, and for all triples with nonempty inputs and Schur
  support.

## Sources

* `notes/inprogress/macdonald_flow_polytope/stabilization.md`, the opening
  summary, item 1, and §§2–3.
* `notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`, §9, "The
  flow resolution conjecture".
* Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd edition (1995),
  Chapter VI, (4.7), p. 322: there is exactly one Macdonald family. This is
  `SymFun.macdonald1995_vi_eq_4_7_exists_unique`.
-/

noncomputable section

open Finset SymFun UnionCorr

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram}

/-- The integral fibre condition for a triple: for every Macdonald family P and
every fibre b of the flow polytope, the fibre sum of b is the specialization of
an integral Laurent polynomial. Terms may cancel within one fibre. The condition
is stronger than integrality of the cleared numerator, which would allow
cancellation between fibres. -/
def IntegralFibres (μ ν lam : YoungDiagram) : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ b ∈ fibres μ ν lam, ∃ p : TorusLaurent,
      (specializeTorusLaurent p : QQt) = fibreSum P μ ν lam b

/-- Adding a pair x to every element of a multiset M multiplies the alternating
character of M by the character of x. -/
theorem alternatingCharacter_shift (M : Multiset (ℕ × Weight)) (x : ℕ × Weight) :
    alternatingCharacter (M.map (fun p => p + x)) = alternatingCharacter M * character x := by
  change (Multiset.map character _).sum = (M.map character).sum * _
  simp only [Multiset.map_map, Function.comp_def, character_add]
  exact Multiset.sum_map_mul_right

/-- The alternating character of a sum of multisets is the sum of their
alternating characters. -/
theorem alternatingCharacter_add (M N : Multiset (ℕ × Weight)) :
    alternatingCharacter (M+N) = alternatingCharacter M + alternatingCharacter N := by simp [alternatingCharacter]

/-- The character of (i, −γ) times the character of (i, γ) is 1. -/
theorem character_inverse (x : ℕ × Weight) :
    character (x.1, -x.2) * character x = 1 := by
  rw [← character_add]
  simp [character, pow_add, ← mul_pow]

/-- Every integral Laurent polynomial p has a finite multiset M of pairs
(homological degree, weight) whose alternating character is the specialization
of p. The proof is by induction on p: a monomial gives one pair in degree 0, and
multiplication by a negative integer raises every homological degree by one. -/
theorem exists_alternatingCharacter (p : TorusLaurent) :
    ∃ M, alternatingCharacter M = (specializeTorusLaurent p : QQt) := by
  induction p using AddMonoidAlgebra.induction_on with
  | of x =>
    refine ⟨{(0, wt2 x.1 x.2)}, ?_⟩
    change _ = (specializeTorusLaurent (AddMonoidAlgebra.single x 1) : QQt)
    simp [alternatingCharacter, wt2_e1, wt2_e2, specializeTorusLaurent_single]
  | add p q hp hq =>
    obtain ⟨M, hm⟩ := hp
    obtain ⟨N, hn⟩ := hq
    exact ⟨M+N, by rw [alternatingCharacter_add, hm, hn, map_add, Subalgebra.coe_add]⟩
  | smul k p hp =>
    obtain ⟨M, hm⟩ := hp
    have pos (n : ℕ) : ∃ N, alternatingCharacter N = (specializeTorusLaurent (n • p) : QQt) := by
      induction n with
      | zero => exact ⟨0, by simp [alternatingCharacter]⟩
      | succ n ih =>
        obtain ⟨N, hn⟩ := ih
        exact ⟨N+M, by rw [alternatingCharacter_add, hn, hm, succ_nsmul, map_add, Subalgebra.coe_add]⟩
    cases k with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using pos n
    | negSucc n =>
      obtain ⟨N, hn⟩ := pos (n+1)
      refine ⟨N.map fun a => a + (1,0), ?_⟩
      rw [alternatingCharacter_shift, hn, Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul, map_neg,
        Subalgebra.coe_neg]
      simp [character]

/-- The input pair x_μ in homological degree 0 whose character is m_μ: the weight with
plane exponents a(μ) and −|μ|(|μ|+1)/2. -/
def inputShift (μ : YoungDiagram) : ℕ × Weight :=
  (0, wt2 (armSum μ) (-↑(μ.size * (μ.size + 1) / 2 : ℕ)))

/-- The character of the input pair x_μ is m_μ. The second exponent is negative
because the second torus variable is u = t⁻¹. -/
theorem character_inputShift (μ : YoungDiagram) :
    character (inputShift μ) = coneMonomial μ := by
  simp only [inputShift, character, pow_zero, one_mul, wt2_e1, wt2_e2, inv_pow,
    zpow_neg, inv_inv, zpow_natCast]
  rfl

/-- If the fibre sum of a fibre b is the specialization of an integral Laurent
polynomial, then the routing sum at the through margins of b is m_μ times the
alternating character of a finite multiset. The proof divides by the character
of the exterior shift of b and by m_μ, both of which are characters of pairs. -/
theorem routing_list {P : YoungDiagram → SymFun QQt}
    {b : Fibre (growingColumns ν lam) (μ.colLen 1)} (hb : b ∈ fibres μ ν lam)
    {p : TorusLaurent} (hp : (specializeTorusLaurent p : QQt) = fibreSum P μ ν lam b) :
    ∃ M, routingSum P μ ν lam (through b) = coneMonomial μ * alternatingCharacter M := by
  obtain ⟨N, hN⟩ := exists_alternatingCharacter p
  let x := inputShift μ
  let y := maskShift ν lam b
  let inv (z : ℕ × Weight) := (z.1, -z.2)
  refine ⟨(N.map (· + inv y)).map (· + inv x), ?_⟩
  rw [alternatingCharacter_shift, alternatingCharacter_shift, hN, hp, fibreSum_eq_routingSum P hb, ← character_inputShift]
  have hx : character (inv x) * character x = 1 := character_inverse x
  have hy : character (inv y) * character y = 1 := character_inverse y
  change _ = character x * ((routingSum P μ ν lam (through b) * character y *
      character (inv y)) * character (inv x))
  rw [mul_assoc (routingSum _ _ _ _ _), mul_comm (character y), hy, mul_one,
    mul_comm (character x), mul_assoc, hx, mul_one]

/-- The integral fibre condition implies the fibre expansion condition. For each
pair of through margins the multiset comes from one fibre with those through
margins, by `MacdonaldFlow.Cone.routing_list`. The multisets must be chosen
before the Macdonald family. Since there is exactly one family (Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd edition (1995), Chapter VI,
(4.7), p. 322, proved as `SymFun.macdonald1995_vi_eq_4_7_exists_unique`), the
choice for that family serves every family. -/
theorem IntegralFibres.fibreExpansion (h : IntegralFibres μ ν lam) :
    FibreExpansion μ ν lam := by
  classical
  obtain ⟨P, hP, hu⟩ := macdonald1995_vi_eq_4_7_exists_unique
  have hbase (m : Margins (growingColumns ν lam)) :
      ∃ M, ∀ b ∈ fibres μ ν lam, through b = m →
        routingSum P μ ν lam m = coneMonomial μ * alternatingCharacter M := by
    by_cases hm : ∃ b ∈ fibres μ ν lam, through b = m
    · obtain ⟨b, hb, rfl⟩ := hm
      obtain ⟨p, hp⟩ := h P hP b hb
      obtain ⟨M, hM⟩ := routing_list hb hp
      exact ⟨M, fun _ _ _ => hM⟩
    · exact ⟨0, fun b hb he => (hm ⟨b,hb,he⟩).elim⟩
  choose base hs using hbase
  refine ⟨base, ?_⟩
  intro Q hQ b hb
  rw [hu Q hQ, fibreSum_eq_routingSum P hb, alternatingCharacter_shift, hs _ b hb rfl, mul_assoc]

/-- The resolved ambient condition and the integral fibre condition imply the flow
resolution property. The proof adds identity pairs, that is,
direct summands A(−a) → A(−a) with identity differential, to the given resolution
(`MacdonaldFlow.Cone.hasFlowResolution_of_expansion`). -/
theorem hasFlowResolution_of_integralFibres (ha : ResolvedAmbient μ ν lam)
    (hi : IntegralFibres μ ν lam) : HasFlowResolution μ ν lam :=
  hasFlowResolution_of_expansion ha hi.fibreExpansion

/-- The flow resolution property implies the integral fibre condition: each fibre
sum is m_μ times the alternating character of the generators labelled by the
fibre. -/
theorem HasFlowResolution.integralFibres (h : HasFlowResolution μ ν lam) :
    IntegralFibres μ ν lam := by
  obtain ⟨_, _, _, _, _, hr⟩ := h
  exact fun P hP _ hb => (hr P hP).integral_fibre hb

/-- For every triple, the flow resolution property holds if and only if the
resolved ambient condition and the integral fibre condition hold. A labelled
resolution gives integral fibre sums. Conversely, integral fibre sums give one
multiset for each pair of through margins, and adding identity pairs to the
given resolution realizes them. There is no support hypothesis, and the
resolution constructed is not minimal. -/
theorem hasFlowResolution_iff_integralFibres (μ ν lam : YoungDiagram) :
    HasFlowResolution μ ν lam ↔ ResolvedAmbient μ ν lam ∧ IntegralFibres μ ν lam :=
  ⟨fun h => ⟨h.resolvedAmbient, h.integralFibres⟩,
    fun h => hasFlowResolution_of_integralFibres h.1 h.2⟩

/-- The flow resolution conjecture holds if and only if the resolved ambient
condition and the integral fibre condition hold for every triple with nonempty
inputs and Schur support. -/
theorem flowResolutionConjecture_iff_integralFibres :
    FlowResolutionConjecture ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      SchurSupported μ ν lam → ResolvedAmbient μ ν lam ∧ IntegralFibres μ ν lam := by
  simp only [FlowResolutionConjecture, hasFlowResolution_iff_integralFibres]

end MacdonaldFlow.Cone
