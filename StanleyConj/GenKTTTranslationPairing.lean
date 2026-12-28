import StanleyConj.SmoothHornMove
import StanleyConj.UnionCycleLocus
import StanleyConj.SmoothLagUnion

/-!
# Pairing simultaneous vertical translation with union tangents

In *Geometric KTT (GKTT) and Hamiltonian separation*
(`notes/geometric_ktt/horn_separation.md`, §2, proof
of the lemma after (3)), the moving child undergoes a common vertical translation.
On each chart the contraction of the trace form is minus the differential of the
x-trace. The cycle-addition equation makes the signed sum vanish on all union
tangents, including at singular points of the reduced correspondence.
-/

noncomputable section

namespace UnionCorr.KTT

open MvPolynomial Matrix WGA StanleySmooth StanleySmooth.Horn SmoothLag Isospectral

variable {ρ μ ν lam : YoungDiagram}

/-- The derivative of the x-trace polynomial in a chart of the triple is the
trace of the corresponding tangent matrix in the x direction. -/
private theorem derivAt_chartTrace_x (ι : ChartVar ρ → TVar μ ν lam)
    (x w : TVar μ ν lam → ℂ) :
    derivAt x (rename ι (chartTracePolynomial ρ (X 0))) w =
      trace (tanMat ρ .x (w ∘ ι)) := by
  have he : chartTracePolynomial ρ (X 0) = trace (genMat ρ .x) := by
    rw [chartTracePolynomial, MvPolynomial.map_X, MvPolynomial.X, ChartBasis.evalPair_monomial]
    simp
  have hr : rename ι (trace (genMat ρ .x)) =
      trace (mulMat ρ ((X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ) ∘ ι) .x) := by
    rw [AddMonoidHom.map_trace]
    change trace ((rename ι).toRingHom.mapMatrix (mulMat ρ X .x)) = _
    rw [map_mulMat]
    simp only [Function.comp_def, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
  rw [he, hr, ← dMat_mulMat_rename ι x w, IdealMatch.dMat]
  simp only [Matrix.trace, diag_apply, map_sum, LinearMap.sum_apply, Matrix.map_apply]

/-- The x-traces of the two input tangent matrices add to the output x-trace.
This is the linearization of the cycle-addition equation for the abscissa. -/
theorem trace_tanMat_x_add {x w : TVar μ ν lam → ℂ}
    (hw : w ∈ tanAt (unionIdeal μ ν lam) x) :
    trace (tanMat μ .x (comp1 w)) + trace (tanMat ν .x (comp2 w)) =
      trace (tanMat lam .x (comp3 w)) := by
  have hf : rename (Sum.inr ∘ Sum.inr) (chartTracePolynomial lam (X 0)) -
      (rename Sum.inl (chartTracePolynomial μ (X 0)) +
        rename (Sum.inr ∘ Sum.inl) (chartTracePolynomial ν (X 0))) ∈ unionIdeal μ ν lam :=
    cycleAdditionIdeal_le_unionIdeal μ ν lam (Ideal.subset_span ⟨X 0, rfl⟩)
  have he := mem_tanAt.mp hw _ hf
  rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, derivAt_chartTrace_x,
    derivAt_chartTrace_x, derivAt_chartTrace_x, sub_eq_zero] at he
  exact he.symm

/-- A unit vertical translation has matrix velocities `[X,A]` and `1 + [Y,A]`
for the same infinitesimal change of monomial basis `A`. -/
def IsVerticalTranslation (x v : ChartVar ρ → ℂ) : Prop :=
  ∃ A : Matrix (Cell ρ) (Cell ρ) ℂ,
    tanMat ρ .x v = mulMat ρ x .x * A - A * mulMat ρ x .x ∧
    tanMat ρ .y v = 1 + (mulMat ρ x .y * A - A * mulMat ρ x .y)

/-- On a chart of a union point, linearized commutation removes the change of
basis from the pairing, leaving minus the x-trace of the projected tangent. -/
theorem IsVerticalTranslation.symp_eq (ι : ChartVar ρ → TVar μ ν lam)
    (hι : ∀ z ∈ unionSet μ ν lam, IsChartPoint ρ (z ∘ ι))
    {x w : TVar μ ν lam → ℂ} {v : ChartVar ρ → ℂ} (hv : IsVerticalTranslation (x ∘ ι) v)
    (hx : IsChartPoint ρ (x ∘ ι)) (hw : w ∈ tanAt (unionIdeal μ ν lam) x) :
    symp ρ v (w ∘ ι) = -trace (tanMat ρ .x (w ∘ ι)) := by
  obtain ⟨A, hX, hY⟩ := hv
  rw [symp, hX, hY]
  simpa using trace_gauge (mulMat ρ (x ∘ ι) .x) (mulMat ρ (x ∘ ι) .y) A 0
    0 1 (tanMat ρ .x (w ∘ ι)) (tanMat ρ .y (w ∘ ι)) hx (by simp)
    (linComm_of_tanAt ι hι hw)

/-- Simultaneous unit vertical translation annihilates the entire union tangent
at any point of the closed union. The three changes of basis may differ. -/
theorem sympT_eq_zero_of_verticalTranslation {x v w : TVar μ ν lam → ℂ}
    (hx : x ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (hμ : IsVerticalTranslation (comp1 x) (comp1 v))
    (hν : IsVerticalTranslation (comp2 x) (comp2 v))
    (hlam : IsVerticalTranslation (comp3 x) (comp3 v))
    (hw : w ∈ tanAt (unionIdeal μ ν lam) x) : sympT μ ν lam v w = 0 := by
  obtain ⟨hx₁, hx₂, hx₃⟩ := chart_points_of_closed_union hx
  have h₁ := hμ.symp_eq Sum.inl (fun _ hz => hz.1) hx₁ hw
  have h₂ := hν.symp_eq (Sum.inr ∘ Sum.inl) (fun _ hz => hz.2.1) hx₂ hw
  have h₃ := hlam.symp_eq (Sum.inr ∘ Sum.inr) (fun _ hz => hz.2.2.1) hx₃ hw
  have he := trace_tanMat_x_add hw
  simp only [sympT, comp1, comp2, comp3] at h₁ h₂ h₃ he ⊢
  rw [h₁, h₂, h₃, ← he]
  abel

/-! ## The infinitesimal change of monomial basis -/

/-- Differentiating a monomial with respect to y lowers its row index by one
and multiplies by the original row index. -/
def verticalLowering (ρ : YoungDiagram) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun b c => if b.val + (1, 0) = c.val then (c.val.1 : ℂ) else 0

/-- In a given column the basis change for substitution by y + t has the
binomial coefficients of the shifted monomials. Other columns contribute zero. -/
private theorem basisChange_vertical_apply (t : ℂ) (b c : Cell ρ) :
    Move.basisChange ρ ![0, t] b c =
      if b.val.2 = c.val.2 then t ^ (c.val.1 - b.val.1) * (c.val.1.choose b.val.1 : ℂ)
      else 0 := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  rw [Move.basisChange, Matrix.of_apply, Move.expansion (P := ![0, t]) rfl i j,
    map_sum, Finset.sum_apply, Finset.sum_eq_single b.val.1]
  · by_cases hb : b.val.1 ≤ i
    · let a : Cell ρ := ⟨(b.val.1, j), ρ.up_left_mem hb le_rfl hc⟩
      rw [map_smul, Move.coeffs_cell a, Pi.smul_apply, smul_eq_mul]
      have ha : b = a ↔ b.val.2 = j := by simp [Subtype.ext_iff, a, Prod.ext_iff]
      simp [Pi.single_apply, ha]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hb)]
  · intro k hk hne
    let a : Cell ρ := ⟨(k, j), ρ.up_left_mem
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) le_rfl hc⟩
    have hba : b ≠ a := fun h => hne (congrArg (fun d : Cell ρ => d.val.1) h.symm)
    rw [map_smul, Move.coeffs_cell a, Pi.smul_apply, Pi.single_eq_of_ne hba, smul_zero]
  · intro h
    have hlt : i < b.val.1 := by simp only [Finset.mem_range] at h; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- With no displacement the monomial basis does not change. -/
private theorem basisChange_vertical_zero (ρ : YoungDiagram) :
    Move.basisChange ρ ![0, 0] = 1 := by
  ext b c
  rw [basisChange_vertical_apply, Matrix.one_apply]
  rcases lt_trichotomy b.val.1 c.val.1 with h | h | h
  · have hne : b ≠ c := fun e => h.ne (congrArg (fun d : Cell ρ => d.val.1) e)
    simp [zero_pow (Nat.sub_ne_zero_of_lt h), hne]
  · have he : b = c ↔ b.val.2 = c.val.2 :=
      ⟨fun e => congrArg (fun d : Cell ρ => d.val.2) e, fun e => Subtype.ext (Prod.ext h e)⟩
    simp [h, he]
  · have hne : b ≠ c := fun e => h.ne (congrArg (fun d : Cell ρ => d.val.1) e.symm)
    simp [Nat.choose_eq_zero_of_lt h, hne]

/-- The coefficient of t in the translated monomial basis is the y derivative. -/
theorem hasDerivAt_basisChange_vertical (b c : Cell ρ) :
    HasDerivAt (fun t : ℂ => Move.basisChange ρ ![0, t] b c) (verticalLowering ρ b c) 0 := by
  have hpow (n : ℕ) : HasDerivAt (fun t : ℂ => t ^ n) (if n = 1 then 1 else 0) 0 := by
    refine (hasDerivAt_pow n (0 : ℂ)).congr_deriv ?_
    rcases n with _ | _ | n <;> simp
  simp only [basisChange_vertical_apply, verticalLowering, Matrix.of_apply, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, add_zero]
  by_cases hj : b.val.2 = c.val.2
  · simp only [hj, ite_true, and_true]
    refine ((hpow (c.val.1 - b.val.1)).mul_const _).congr_deriv ?_
    by_cases hi : b.val.1 + 1 = c.val.1
    · simp [← hi, Nat.choose_succ_self_right]
    · have hne : c.val.1 - b.val.1 ≠ 1 := by omega
      simp [hi, hne]
  · simpa only [hj, ite_false, and_false] using hasDerivAt_const (0 : ℂ) (0 : ℂ)

/-! ## Translation in the chart coordinates -/

/-- The entrywise product rule for two matrix curves at zero. -/
private theorem hasDerivAt_matrix_product {ι : Type} [Fintype ι]
    {A B : ℂ → Matrix ι ι ℂ} {A' B' : Matrix ι ι ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) 0) (i j : ι) :
    HasDerivAt (fun t => (A t * B t) i j) ((A' * B 0 + A 0 * B') i j) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).fun_mul (hB k j)

/-- Matrix velocity for unit vertical translation. The scalar term occurs only
in the y matrix, and both matrices use the derivative of the same basis. -/
def verticalMatrix (x : ChartVar ρ → ℂ) (d : Dir) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  (if d = .y then 1 else 0) +
    (mulMat ρ x d * verticalLowering ρ - verticalLowering ρ * mulMat ρ x d)

/-- Translation of the support by t uses substitution by y − t in the ideal.
In the shifted monomial basis, multiplication by y increases by t. -/
private theorem mulMat_vertical (x : ChartVar ρ → ℂ) (t : ℂ) (d : Dir) :
    mulMat ρ (Move.move ![0, -t] x) d =
      Move.basisChange ρ ![0, -t] * (mulMat ρ x d + t • (if d = .y then 1 else 0)) *
        Move.basisChange ρ ![0, t] := by
  have he : -(![0, -t] : Fin 2 → ℂ) = ![0, t] := by funext i; fin_cases i <;> simp
  rw [Move.mulMat_move (P := ![0, -t]) rfl, he]
  cases d <;> simp [Move.offset]

/-- Every entry of a translated multiplication matrix has derivative given by
the scalar shift and the commutator, including the fixed interior columns. -/
theorem hasDerivAt_mulMat_vertical (x : ChartVar ρ → ℂ) (d : Dir) (b c : Cell ρ) :
    HasDerivAt (fun t : ℂ => mulMat ρ (Move.move ![0, -t] x) d b c)
      (verticalMatrix x d b c) 0 := by
  let B (t : ℂ) := Move.basisChange ρ ![0, t]
  let E : Matrix (Cell ρ) (Cell ρ) ℂ := if d = .y then 1 else 0
  let M (t : ℂ) := mulMat ρ x d + t • E
  have hB (i j : Cell ρ) : HasDerivAt (fun t => B t i j) (verticalLowering ρ i j) 0 :=
    hasDerivAt_basisChange_vertical i j
  have hN (i j : Cell ρ) : HasDerivAt (fun t : ℂ => B (-t) i j) ((-verticalLowering ρ) i j) 0 := by
    have he : HasDerivAt (fun t => B t i j) (verticalLowering ρ i j) (-(0 : ℂ)) := by
      rw [neg_zero]; exact hB i j
    simpa [Function.comp_def] using he.comp 0 (hasDerivAt_id' (0 : ℂ)).fun_neg
  have hM (i j : Cell ρ) : HasDerivAt (fun t => M t i j) (E i j) 0 := by
    simpa [M] using (hasDerivAt_const (0 : ℂ) (mulMat ρ x d i j)).fun_add
      ((hasDerivAt_id' (0 : ℂ)).mul_const (E i j))
  have h := hasDerivAt_matrix_product (A := fun t => B (-t) * M t) (B := B)
    (hasDerivAt_matrix_product (A := fun t => B (-t)) (B := M) hN hM) hB b c
  simp only [mulMat_vertical]
  refine h.congr_deriv ?_
  simp only [B, M, neg_zero, basisChange_vertical_zero, zero_smul, add_zero, Matrix.neg_mul,
    Matrix.one_mul, Matrix.mul_one, verticalMatrix, E, Matrix.add_apply, Matrix.neg_apply,
    Matrix.sub_apply]
  abel

/-- The chart velocity consists of the border entries of the two matrix
velocities for translation by one unit of y per unit time. -/
def verticalVelocity (x : ChartVar ρ → ℂ) (i : ChartVar ρ) : ℂ :=
  verticalMatrix x i.val.1 i.val.2.1 i.val.2.2

/-- The border coordinates give the derivative of the translated chart point. -/
theorem hasDerivAt_move_vertical (x : ChartVar ρ → ℂ) :
    HasDerivAt (fun t : ℂ => Move.move ![0, -t] x) (verticalVelocity x) 0 := by
  apply hasDerivAt_pi.mpr
  rintro ⟨⟨d, b, c⟩, hi⟩
  have h := hasDerivAt_mulMat_vertical x d b c
  simp only [mulMat, dite_eq_left hi] at h
  exact h

/-- Differentiation recovers the entire pair of matrices from the border
velocities since every interior column is constant along translation. -/
theorem tanMat_verticalVelocity (x : ChartVar ρ → ℂ) (d : Dir) :
    tanMat ρ d (verticalVelocity x) = verticalMatrix x d := by
  ext b c
  refine HasDerivAt.unique ?_ (hasDerivAt_mulMat_vertical x d b c)
  simp only [mulMat, WGA.tanMat_apply]
  by_cases h : step d c.val ∉ ρ.cells
  · simp only [dite_eq_left h]
    exact hasDerivAt_pi.mp (hasDerivAt_move_vertical x) ⟨(d, b, c), h⟩
  · simp only [dite_eq_right h]
    exact hasDerivAt_const _ _

/-- The infinitesimal basis change of the chart velocity is row lowering. -/
theorem isVerticalTranslation_verticalVelocity (x : ChartVar ρ → ℂ) :
    IsVerticalTranslation x (verticalVelocity x) := by
  refine ⟨verticalLowering ρ, ?_, ?_⟩ <;> simp [tanMat_verticalVelocity, verticalMatrix]

/-- Successive vertical translations of a chart point add their displacements.
The two substitutions agree on plane coordinates and therefore give the same
ideal in the chart with the prescribed monomial basis. -/
theorem move_vertical_add {x : ChartVar ρ → ℂ} (hx : IsChartPoint ρ x) (s t : ℂ) :
    Move.move ![0, -t] (Move.move ![0, -s] x) = Move.move ![0, -(t + s)] x := by
  have hp (a : ℂ) : (![0, -a] : Fin 2 → ℂ) 0 = 0 := rfl
  have hcomp : (planeTranslation ![0, -t]).toAlgHom.comp (planeTranslation ![0, -s]).toAlgHom =
      (planeTranslation ![0, -(t + s)]).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change planeTranslation ![0, -t] (planeTranslation ![0, -s] (X i)) =
      planeTranslation ![0, -(t + s)] (X i)
    have hc (a : ℂ) : planeTranslation ![0, -t] (C a) = C a :=
      (planeTranslation ![0, -t]).commutes a
    rw [Move.coord, map_add, Move.coord, hc, Move.coord]
    fin_cases i <;> simp
    abel
  have hs := Move.isChartPoint_move (hp s) hx
  have hts := Move.isChartPoint_move (hp (t + s)) hx
  refine (chart_of_monomialBasis ρ _ (chart_monomialBasis ρ _ hts).1).unique
    ⟨Move.isChartPoint_move (hp t) hs, ?_⟩ ⟨hts, rfl⟩
  rw [Move.pointIdeal_move (hp t) hs, Move.pointIdeal_move (hp s) hx,
    Move.pointIdeal_move (hp (t + s)) hx, Ideal.map_map]
  congr 1
  exact congrArg AlgHom.toRingHom hcomp

/-- Along the full vertical translation path, the velocity at displacement s
is the same chart formula evaluated at the translated point. -/
theorem hasDerivAt_move_vertical_at {x : ChartVar ρ → ℂ} (hx : IsChartPoint ρ x) (s : ℂ) :
    HasDerivAt (fun t : ℂ => Move.move ![0, -t] x)
      (verticalVelocity (Move.move ![0, -s] x)) s := by
  have h : HasDerivAt (fun t : ℂ => Move.move ![0, -t] (Move.move ![0, -s] x))
      (verticalVelocity (Move.move ![0, -s] x)) (s - s) := by
    rw [sub_self]
    exact hasDerivAt_move_vertical _
  simpa only [move_vertical_add hx, sub_add_cancel] using h.comp_sub_const s s

/-! ## Simultaneous translation of a union point -/

/-- The velocity of the two inputs and the output under the same unit
vertical translation. -/
def verticalVelocityT (x : TVar μ ν lam → ℂ) : TVar μ ν lam → ℂ :=
  Sum.elim (verticalVelocity (comp1 x))
    (Sum.elim (verticalVelocity (comp2 x)) (verticalVelocity (comp3 x)))

/-- The signed trace form pairs simultaneous vertical translation with every
union tangent to zero, with no disjointness assumption on the base point. -/
theorem sympT_verticalVelocityT {x w : TVar μ ν lam → ℂ}
    (hx : x ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (hw : w ∈ tanAt (unionIdeal μ ν lam) x) :
    sympT μ ν lam (verticalVelocityT x) w = 0 :=
  sympT_eq_zero_of_verticalTranslation hx (isVerticalTranslation_verticalVelocity (comp1 x))
    (isVerticalTranslation_verticalVelocity (comp2 x))
    (isVerticalTranslation_verticalVelocity (comp3 x)) hw

/-- `verticalVelocityT x` is the complex derivative at t = 0 of the common
translation of the three charts by t in the ordinate direction. -/
theorem hasDerivAt_triple_vertical (x : TVar μ ν lam → ℂ) :
    HasDerivAt (fun t : ℂ => Move.triple ![0, -t] x) (verticalVelocityT x) 0 := by
  apply hasDerivAt_pi.mpr
  rintro (i | i | i)
  · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical (comp1 x)) i
  · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical (comp2 x)) i
  · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical (comp3 x)) i

/-- For a point x of the closed union, the derivative of its vertical
translate at any parameter s is `verticalVelocityT` at the translate for that
parameter. In (2) this gives the velocity of the translated triple at every
point of the path. -/
theorem hasDerivAt_triple_vertical_at {x : TVar μ ν lam → ℂ}
    (hx : x ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (s : ℂ) :
    HasDerivAt (fun t : ℂ => Move.triple ![0, -t] x)
      (verticalVelocityT (Move.triple ![0, -s] x)) s := by
  obtain ⟨hμ, hν, hlam⟩ := chart_points_of_closed_union hx
  apply hasDerivAt_pi.mpr
  rintro (i | i | i)
  · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical_at hμ s) i
  · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical_at hν s) i
  · exact hasDerivAt_pi.mp (hasDerivAt_move_vertical_at hlam s) i

/-- Displacement zero fixes all three lists of border entries. -/
theorem triple_vertical_zero (x : TVar μ ν lam → ℂ) : Move.triple ![0, 0] x = x := by
  have h {ρ : YoungDiagram} (z : ChartVar ρ → ℂ) : Move.move ![0, 0] z = z := by
    funext i
    obtain ⟨⟨d, b, c⟩, hi⟩ := i
    have he := congrArg (fun M : Matrix (Cell ρ) (Cell ρ) ℂ => M b c) (mulMat_vertical z 0 d)
    simpa only [neg_zero, basisChange_vertical_zero, zero_smul, add_zero, Matrix.one_mul,
      Matrix.mul_one, mulMat, dite_eq_left hi] using he
  rw [Move.triple, h, h, h]
  funext i
  rcases i with i | i | i <;> rfl

/-- Vertical translation preserves the closed union. For a fixed displacement
the map is affine, so each pullback of a union equation vanishes on the
disjoint graph and hence on its closure. -/
theorem triple_mem_closed_union {x : TVar μ ν lam → ℂ} {P : Fin 2 → ℂ} (hP : P 0 = 0)
    (hx : x ∈ zeroLocus ℂ (unionIdeal μ ν lam)) :
    Move.triple P x ∈ zeroLocus ℂ (unionIdeal μ ν lam) := by
  let g (i : TVar μ ν lam) :=
    linPoly x ((LinearMap.proj i).comp (Move.linearT μ ν lam P)) + C (Move.triple P x i)
  have hg (z : TVar μ ν lam → ℂ) : (fun i => aeval z (g i)) = Move.triple P z := by
    funext i
    simp only [aeval_eq_eval, g, map_add, Move.eval_linPoly, eval_C]
    change Move.linearT μ ν lam P (z - x) i + Move.triple P x i = _
    rw [← Move.triple_sub, Pi.sub_apply, sub_add_cancel]
  have he (z : TVar μ ν lam → ℂ) (f : MvPolynomial (TVar μ ν lam) ℂ) :
      aeval z (aeval g f) = aeval (Move.triple P z) f := by
    rw [← AlgHom.comp_apply, comp_aeval, hg]
  intro f hf
  rw [← he]
  apply hx
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [he]
  exact mem_vanishingIdeal_iff.mp hf _ (Move.triple_mem_unionSet hP hz)

/-- Along a differentiable curve the derivative of polynomial evaluation
is the algebraic directional derivative used in `tanAt`. -/
private theorem hasDerivAt_eval_curve {σ : Type} [Fintype σ] {p : ℂ → σ → ℂ} {v : σ → ℂ}
    (hp : HasDerivAt p v 0) (f : MvPolynomial σ ℂ) :
    HasDerivAt (fun t => eval (p t) f) (derivAt (p 0) f v) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, IdealMatch.derivAt_C]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply]
    exact hf.fun_add hg
  | mul_X f i hf =>
    simp only [map_mul, eval_X, derivAt_mul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, IdealMatch.derivAt_X]
    refine (hf.fun_mul (hasDerivAt_pi.mp hp i)).congr_deriv ?_
    ring

/-- The simultaneous vertical velocity is itself a union tangent at every
point of the closed union. Differentiate each equation along translation. -/
theorem verticalVelocityT_mem_tanAt {x : TVar μ ν lam → ℂ}
    (hx : x ∈ zeroLocus ℂ (unionIdeal μ ν lam)) :
    verticalVelocityT x ∈ tanAt (unionIdeal μ ν lam) x := by
  apply mem_tanAt.mpr
  intro f hf
  have he : (fun t : ℂ => eval (Move.triple ![0, -t] x) f) = fun _ => 0 := by
    funext t
    exact (triple_mem_closed_union (P := ![0, -t]) rfl hx) f hf
  have hd := hasDerivAt_eval_curve (hasDerivAt_triple_vertical x) f
  rw [he, neg_zero, triple_vertical_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

end UnionCorr.KTT
end
