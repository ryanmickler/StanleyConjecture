import StanleyConj.GenKTTConeTransport
import StanleyConj.GenKTTColumnTrace
import StanleyConj.GenTCCharts

/-!
# The cone of a displaced child in Geometric KTT

In the path (2) of `notes/geometric_ktt/horn_separation.md` the first child is translated to
ordinate one at `s = 1`. The product of cones at the disjoint point therefore involves the
tangent cone of this child at its displaced point. This module identifies that cone with the
tangent cone at the monomial point. In coordinates centered at the two points the translation is
linear, and pullback along it identifies the two tangent cone ideals and preserves horizontal
weights.

`GenKTTConeProduct.lean` and `GenKTTHorizontalProduct.lean` use the result for the product of
cones at the monomial points, as in §6 of the same note.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn

variable (T : Triple) {P : Fin 2 → ℂ}

/-- The pullback of polynomials along the linear part of the common translation of the three
diagrams by `P`. -/
private def movePull (P : Fin 2 → ℂ) : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial T.V ℂ :=
  Move.pull 0 (Move.linearT T.1 T.2.1 T.2.2 P)

/-- The pullback of each variable is a linear form. -/
private theorem movePull_linear (P : Fin 2 → ℂ) (i : T.V) :
    (movePull T P (X i)).IsHomogeneous 1 := by
  rw [movePull, Move.pull, aeval_X]
  exact Cor44Init.linPoly_zero_isHomogeneous _

/-- For a vertical vector `P`, the pullback along translation by `-P` followed by the pullback
along translation by `P` is the identity. This holds on all polynomials in the chart coordinates,
not only modulo the ideal of the union correspondence. -/
private theorem movePull_comp (hP : P 0 = 0) :
    (movePull T P).comp (movePull T (-P)) = AlgHom.id ℂ _ := by
  apply DFunLike.ext
  intro f
  apply MvPolynomial.funext
  intro z
  rw [AlgHom.comp_apply, AlgHom.id_apply, movePull, movePull,
    Move.eval_pull, Move.eval_pull, sub_zero, sub_zero]
  suffices Move.linearT T.1 T.2.1 T.2.2 (-P) (Move.linearT T.1 T.2.1 T.2.2 P z) = z by
    rw [this]
  funext i
  rcases i with i | i | i
  · exact congrFun (Move.linear_neg hP (comp1 z)) i
  · exact congrFun (Move.linear_neg hP (comp2 z)) i
  · exact congrFun (Move.linear_neg hP (comp3 z)) i

/-- Pulling a centered polynomial back along the differential agrees with
centering the affine pullback at the original point. -/
private theorem movePull_transl (P : Fin 2 → ℂ) (p : T.V → ℂ) (f : MvPolynomial T.V ℂ) :
    movePull T P (Window.transl (Move.triple P p) f) =
      Window.transl p (Move.translatePoly T.1 T.2.1 T.2.2 P f) := by
  apply MvPolynomial.funext
  intro z
  rw [movePull, Move.eval_pull, sub_zero, ChartNum.eval_transl, ChartNum.eval_transl,
    Move.eval_translatePoly]
  have h := Move.triple_sub P (z + p) p
  rw [add_sub_cancel_right] at h
  exact congrArg (fun x => eval x f) (sub_eq_iff_eq_add.mp h).symm

/-- Let the vertical translation by `P` take the chart point `p` to `q`. It preserves the ideal
of the union correspondence, so pullback along its linear part sends the tangent cone ideal at
`q` into the tangent cone ideal at `p`. -/
private theorem movePull_mem (hP : P 0 = 0) {p q : T.V → ℂ} (hpq : Move.triple P p = q)
    (f : MvPolynomial T.V ℂ) (hf : f ∈ T.coneAt q) :
    movePull T P f ∈ T.coneAt p := by
  subst q
  refine tangentCone_map_mem (movePull T P) (movePull T P) _ _ (movePull_linear T P)
    (fun _ => by rw [sub_self]; exact zero_mem _) 1 (by simp) ?_ f hf
  intro g hg
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (fun b => ⟨_, transl_transl_neg _ b⟩)).mp hg
  rw [one_mul, movePull_transl]
  exact Ideal.mem_map_of_mem _ (Move.translatePoly_mem hP ha)

/-- A nonzero entry of the vertical change of basis connects monomials
in the same column, since it commutes with the column-number diagonal. -/
private theorem move_column_eq {ρ : YoungDiagram} (hP : P 0 = 0) {b c : Cell ρ}
    (h : Move.basisChange ρ P b c ≠ 0) : b.val.2 = c.val.2 := by
  have he := congrArg (fun M : Matrix (Cell ρ) (Cell ρ) ℂ => M b c)
    (columnDiagonal_mul_basisChange (ρ := ρ) hP (fun j => (j : ℂ)))
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  rw [mul_comm] at he
  exact_mod_cast mul_left_cancel₀ h he

/-- Let `P` be vertical. If all coordinates of `z` with the same horizontal weight as the
coordinate `i` are zero, then the coordinate `i` of the image of `z` under the linear part of the
translation is zero. This is the statement for a single chart. -/
private theorem move_linear_zero {ρ : YoungDiagram} (hP : P 0 = 0)
    (z : ChartVar ρ → ℂ) (i : ChartVar ρ)
    (hz : ∀ j, chartWt ρ j .e1 = chartWt ρ i .e1 → z j = 0) :
    Move.linear ρ P z i = 0 := by
  change (Move.basisChange ρ P * tanMat ρ i.val.1 z * Move.basisChange ρ (-P))
    i.val.2.1 i.val.2.2 = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : Move.basisChange ρ (-P) c i.val.2.2 = 0
  · rw [hc, mul_zero]
  have ec := move_column_eq (P := -P) (by simp [hP]) hc
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : Move.basisChange ρ P i.val.2.1 b = 0
  · rw [hb, zero_mul]
  have eb := move_column_eq hP hb
  apply mul_eq_zero_of_right
  rw [tanMat_apply]
  split
  · apply hz
    simp [chartWt, cellWt, eb, ec]
  · rfl

/-- The statement of `move_linear_zero` for the product of the three charts. -/
private theorem move_linearT_zero (hP : P 0 = 0) (z : T.V → ℂ) (i : T.V)
    (hz : ∀ j, T.horizontal j = T.horizontal i → z j = 0) :
    Move.linearT T.1 T.2.1 T.2.2 P z i = 0 := by
  rcases i with i | i | i
  · exact move_linear_zero hP (comp1 z) i (fun j => hz (.inl j))
  · exact move_linear_zero hP (comp2 z) i (fun j => hz (.inr (.inl j)))
  · exact move_linear_zero hP (comp3 z) i (fun j => hz (.inr (.inr j)))

/-- For vertical `P` the pullback of each variable is homogeneous for the horizontal weights, of
the same weight as the variable. -/
private theorem movePull_horizontal (hP : P 0 = 0) (i : T.V) :
    (movePull T P (X i)).IsWeightedHomogeneous T.horizontal (T.horizontal i) := by
  rw [movePull, Move.pull, aeval_X]
  simp only [linPoly, Pi.zero_apply, C_0, sub_zero, LinearMap.comp_apply, LinearMap.proj_apply]
  apply IsWeightedHomogeneous.sum
  intro j _
  by_cases h : T.horizontal j = T.horizontal i
  · rw [← h]
    exact (isWeightedHomogeneous_X ℂ T.horizontal j).C_mul _
  have hz := move_linearT_zero T hP (Pi.single j 1) i fun k hk =>
    Pi.single_eq_of_ne (fun he : k = j => h (he ▸ hk)) _
  rw [hz, map_zero, zero_mul]
  exact isWeightedHomogeneous_zero _ _ _

/-- Vertical translation from the monomial point of `T` to its displaced point gives a linear
change of chart coordinates that preserves horizontal weights and identifies the tangent cone
ideals at the two points. The pullback goes from polynomials centered at the displaced point to
polynomials centered at the monomial point. It uses the vector `-![0, 1]`, because `Move.triple
P` subtracts `P` from the support. -/
def Triple.displacedConeTransport : ConeTransport T 0 T.displaced := by
  let P : Fin 2 → ℂ := ![0,1]
  have hp : P 0 = 0 := rfl
  have hn : (-P) 0 = 0 := by simp [hp]
  have hinv := movePull_comp T hn
  rw [neg_neg] at hinv
  refine ⟨AlgEquiv.ofAlgHom _ _ hinv (movePull_comp T hp), movePull_linear T (-P),
    movePull_horizontal T hn, ?_⟩
  intro f
  change movePull T (-P) f ∈ T.coneAt 0 ↔ f ∈ T.coneAt T.displaced
  refine ⟨fun h => ?_, movePull_mem T hn rfl f⟩
  have hm := movePull_mem T hp T.displaced_back _ h
  change ((movePull T P).comp (movePull T (-P))) f ∈ _ at hm
  rwa [movePull_comp T hp, AlgHom.id_apply] at hm

/-- There is a linear automorphism `L` of the polynomial ring in the chart coordinates such that
`L f` lies in the tangent cone ideal at the monomial point if and only if `f` lies in the tangent
cone ideal at the displaced point. -/
theorem Triple.displaced_cone_equiv :
    ∃ L : MvPolynomial T.V ℂ ≃ₐ[ℂ] MvPolynomial T.V ℂ,
      (∀ i, (L (X i)).IsHomogeneous 1) ∧
      ∀ f, L f ∈ T.tc ↔ f ∈ T.coneAt T.displaced := by
  refine ⟨T.displacedConeTransport.pull, T.displacedConeTransport.linear, fun f => ?_⟩
  simpa only [Triple.coneAt, tcAt_zero, Triple.tc] using T.displacedConeTransport.equations f

/-- For every triple, vertical translation induces a linear isomorphism from the coordinate ring
of the tangent cone at the displaced point to that of the tangent cone at the monomial point. -/
theorem Triple.displaced_cone_iso :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.coneAt T.displaced) ≃ₐ[ℂ]
      (MvPolynomial T.V ℂ ⧸ T.tc), IsLinearIso e := by
  rw [Triple.tc, ← tcAt_zero]
  exact T.displacedConeTransport.quotient

end UnionCorr.KTT
