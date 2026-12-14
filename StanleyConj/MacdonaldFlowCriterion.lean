import StanleyConj.MacdonaldFlowRouting
import StanleyConj.MacdonaldExists

/-!
# The flow resolution criterion

With the labelling in `b5711f0:notes/macdonald_flow_resolution.md`, §9,
every integral Laurent fibre can be written as a finite signed list.
The direct factors are characters, hence units, and the list after
removing the mask depends only on the through margins. Stabilization
therefore reduces the conjecture to the ambient identity in a presentation
admitting a finite graded free resolution and integrality of the fibre sums.
-/

noncomputable section

open Finset SymFun UnionCorr

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram}

/-- For every Macdonald family and each feasible direct mask and pair
of total margins, the sum of the physical weights in that fibre is
the specialization of an integral Laurent polynomial. Cancellation
is allowed among the routings of the fibre. Integrality of the
whole numerator alone would allow cancellation across fibres as well. -/
def IntegralFibres (μ ν lam : YoungDiagram) : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ b ∈ fibres μ ν lam, ∃ p : TorusLaurent,
      (specializeTorusLaurent p : QQt) = fibreSum P μ ν lam b

/-- The exterior shift multiplies the entire signed list by a single character. -/
theorem euler_shift (M : Multiset (ℕ × Weight)) (x : ℕ × Weight) :
    euler (M.map (fun p => p + x)) = euler M * character x := by
  change (Multiset.map character _).sum = (M.map character).sum * _
  simp only [Multiset.map_map, Function.comp_def, character_add]
  exact Multiset.sum_map_mul_right

/-- Disjoint union of generator lists adds their signed characters. -/
theorem euler_add (M N : Multiset (ℕ × Weight)) :
    euler (M+N) = euler M + euler N := by simp [euler]

/-- The inverse character keeps the parity and negates the weight. -/
theorem character_inverse (x : ℕ × Weight) :
    character (x.1, -x.2) * character x = 1 := by
  rw [← character_add]
  simp [character, pow_add, ← mul_pow]

/-- Write any integral Laurent polynomial as the signed Euler character of a
finite list. A negative coefficient changes the parity of the corresponding
copies, independently of their two torus exponents. -/
theorem exists_euler (p : TorusLaurent) :
    ∃ M, euler M = (specializeTorusLaurent p : QQt) := by
  induction p using AddMonoidAlgebra.induction_on with
  | of x =>
    refine ⟨{(0, wt2 x.1 x.2)}, ?_⟩
    change _ = (specializeTorusLaurent (AddMonoidAlgebra.single x 1) : QQt)
    simp [euler, wt2_e1, wt2_e2, specializeTorusLaurent_single]
  | add p q hp hq =>
    obtain ⟨M, hm⟩ := hp
    obtain ⟨N, hn⟩ := hq
    exact ⟨M+N, by rw [euler_add, hm, hn, map_add, Subalgebra.coe_add]⟩
  | smul k p hp =>
    obtain ⟨M, hm⟩ := hp
    have pos (n : ℕ) : ∃ N, euler N = (specializeTorusLaurent (n • p) : QQt) := by
      induction n with
      | zero => exact ⟨0, by simp [euler]⟩
      | succ n ih =>
        obtain ⟨N, hn⟩ := ih
        exact ⟨N+M, by rw [euler_add, hn, hm, succ_nsmul, map_add, Subalgebra.coe_add]⟩
    cases k with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using pos n
    | negSucc n =>
      obtain ⟨N, hn⟩ := pos (n+1)
      refine ⟨N.map fun a => a + (1,0), ?_⟩
      rw [euler_shift, hn, Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul, map_neg,
        Subalgebra.coe_neg]
      simp [character]

/-- The common input monomial is itself an even torus character. -/
def inputShift (μ : YoungDiagram) : ℕ × Weight :=
  (0, wt2 (armSum μ) (-↑(μ.size * (μ.size + 1) / 2 : ℕ)))

/-- The exponent of t on the input becomes a negative second weight since
the torus variables are q and the inverse of t. -/
theorem character_inputShift (μ : YoungDiagram) :
    character (inputShift μ) = coneMonomial μ := by
  simp only [inputShift, character, pow_zero, one_mul, wt2_e1, wt2_e2, inv_pow,
    zpow_neg, inv_inv, zpow_natCast]
  rfl

/-- Removing the direct and common characters from one integral fibre
produces a signed list for its routing sum. -/
theorem routing_list {P : YoungDiagram → SymFun QQt}
    {b : Fibre (growingColumns ν lam) (μ.colLen 1)} (hb : b ∈ fibres μ ν lam)
    {p : TorusLaurent} (hp : (specializeTorusLaurent p : QQt) = fibreSum P μ ν lam b) :
    ∃ M, routingSum P μ ν lam (through b) = coneMonomial μ * euler M := by
  obtain ⟨N, hN⟩ := exists_euler p
  let x := inputShift μ
  let y := maskShift ν lam b
  let inv (z : ℕ × Weight) := (z.1, -z.2)
  refine ⟨(N.map (· + inv y)).map (· + inv x), ?_⟩
  rw [euler_shift, euler_shift, hN, hp, fibreSum_eq_routingSum P hb, ← character_inputShift]
  have hx : character (inv x) * character x = 1 := character_inverse x
  have hy : character (inv y) * character y = 1 := character_inverse y
  change _ = character x * ((routingSum P μ ν lam (through b) * character y *
      character (inv y)) * character (inv x))
  rw [mul_assoc (routingSum _ _ _ _ _), mul_comm (character y), hy, mul_one,
    mul_comm (character x), mul_assoc, hx, mul_one]

/-- One integral fibre at each pair of through margins suffices to choose
the signed lists. For the independence of P we use Macdonald, *Symmetric
Functions and Hall Polynomials*, 2nd edition (1995), VI (4.7), p. 322,
as proved in `SymFun.macdonald1995_vi_eq_4_7_exists_unique`. -/
theorem IntegralFibres.fibreExpansion (h : IntegralFibres μ ν lam) :
    FibreExpansion μ ν lam := by
  classical
  obtain ⟨P, hP, hu⟩ := macdonald1995_vi_eq_4_7_exists_unique
  have hbase (m : Margins (growingColumns ν lam)) :
      ∃ M, ∀ b ∈ fibres μ ν lam, through b = m →
        routingSum P μ ν lam m = coneMonomial μ * euler M := by
    by_cases hm : ∃ b ∈ fibres μ ν lam, through b = m
    · obtain ⟨b, hb, rfl⟩ := hm
      obtain ⟨p, hp⟩ := h P hP b hb
      obtain ⟨M, hM⟩ := routing_list hb hp
      exact ⟨M, fun _ _ _ => hM⟩
    · exact ⟨0, fun b hb he => (hm ⟨b,hb,he⟩).elim⟩
  choose base hs using hbase
  refine ⟨base, ?_⟩
  intro Q hQ b hb
  rw [hu Q hQ, fibreSum_eq_routingSum P hb, euler_shift, hs _ b hb rfl, mul_assoc]

/-- The geometric input and integral fibre sums suffice for a labelled resolution.
The proof constructs the extra maps by direct sums with identities. -/
theorem hasFlowResolution_of_integralFibres (ha : ResolvedAmbient μ ν lam)
    (hi : IntegralFibres μ ν lam) : HasFlowResolution μ ν lam :=
  hasFlowResolution_of_expansion ha hi.fibreExpansion

/-- The converse integrality condition holds for every feasible fibre. -/
theorem HasFlowResolution.integralFibres (h : HasFlowResolution μ ν lam) :
    IntegralFibres μ ν lam := by
  obtain ⟨_, _, _, _, _, hr⟩ := h
  exact fun P hP _ hb => (hr P hP).integral_fibre hb

/-- For a single triple, a flow-labelled resolution exists exactly when
the triple satisfies `ResolvedAmbient` and the flow sums satisfy
`IntegralFibres`. A labelling gives integral signed characters on each
fibre. Conversely, removing the mask character gives one signed list
per pair of through margins. Adding identity complexes to the given
resolution realizes those lists. The equivalence has no support
hypothesis and makes no assertion of minimality. -/
theorem hasFlowResolution_iff_integralFibres (μ ν lam : YoungDiagram) :
    HasFlowResolution μ ν lam ↔ ResolvedAmbient μ ν lam ∧ IntegralFibres μ ν lam :=
  ⟨fun h => ⟨h.resolvedAmbient, h.integralFibres⟩,
    fun h => hasFlowResolution_of_integralFibres h.1 h.2⟩

/-- The all-triples conjecture is equivalent to the ordinary geometric
input and integral Laurent fibre sums on the original domain. -/
theorem flowResolutionConjecture_iff_integralFibres :
    FlowResolutionConjecture ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      Supported μ ν lam → ResolvedAmbient μ ν lam ∧ IntegralFibres μ ν lam := by
  simp only [FlowResolutionConjecture, hasFlowResolution_iff_integralFibres]

end MacdonaldFlow.Cone
