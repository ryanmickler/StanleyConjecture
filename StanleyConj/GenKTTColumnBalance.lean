import StanleyConj.GenKTTColumnMotion
import StanleyConj.GenKTTInterpolation
import StanleyConj.GenKTTOutput
import StanleyConj.GenKTTShiftOrder
import StanleyConj.GenKTTShiftRows
import StanleyConj.GenKTTShiftTests

/-!
# The signed column identity at a tight Horn inequality

Let the columns of the three diagrams move horizontally, and suppose that the motion is tangent to
the union at the monomial point. This module proves that the linear form of (4) in §3 of
`notes/geometric_ktt/horn_separation.md` vanishes on the motion (`column_balance_of_union`), for a
tight Horn inequality whose index coefficient is any positive number.
`Triple.terminal.triple_balance` applies this to the separation tests of `GenKTTColumnMotion` at a
terminal triple, and `GenKTTProportion` deduces that the selection is proportional.

For the proof, each selected output rectangle is translated to first order by the average velocity
of its columns. The tests on tuples of points still apply to the translated rectangles
(`detects_shifted`). They give a divisibility between the products of the input rows and of the
translated output rows (`order_of_row_tests`), and the identity follows by comparing next
coefficients.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn

variable {μ ν lam : YoungDiagram} {k : ℕ} {α β γ : YoungDiagram}

/-- **Tests on translated output rectangles.** Let `φ` be a point of the union over the dual numbers
whose output varies by the column motion with partial sums `h`. Assume the graph density property
and a nonempty output. Let `σ` be a map from the dual numbers to a ring `A`. For each slot `j` let
the output row `r j` have length `b j + 1`, and let `x j` and `y j` be elements of `A` with
`x j ^ (b j + 1) = 0` and `y j ^ (r j + 1) = 0`.

Let `u` be a polynomial in `k` slots that vanishes on every ordered `k`-tuple of points of every
separated configuration of the disjoint graph. Then `u`, with coefficients specialized by `φ` and
`σ`, also vanishes at the slots with ordinates `y j` and translated abscissas
`x j + σ (rowShift h (b j))`. The translation is `ε` times the average velocity of the columns of
row `r j`. -/
theorem detects_shifted {A : Type} [CommRing A] (hd : GraphDensity μ ν lam)
    (φ : Horn.Ambient μ ν lam →+* DualNumber ℂ)
    (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ) (hlam : (0, 0) ∈ lam.cells)
    (h : ℕ → ℂ) (hh : h 0 = 0)
    (h₃ : φ ∘ output μ ν lam =
      (fun q => TrivSqZeroExt.inr (columnShift lam h q) : ChartVar lam → DualNumber ℂ))
    (b r : Fin k → ℕ) (hb : ∀ j, b j + 1 = lam.rowLen (r j))
    (σ : DualNumber ℂ →+* A) (x y : Fin k → A)
    (hx : ∀ j, x j ^ (b j + 1) = 0) (hy : ∀ j, y j ^ (r j + 1) = 0)
    (u : Slots k (Horn.Ambient μ ν lam))
    (hu : ∀ p ∈ tuples k (configurations μ ν lam), p.value u = 0) :
    eval₂Hom (eval₂Hom (σ.comp φ) y) (fun j => x j + σ (rowShift h (b j))) u = 0 := by
  refine detects_of_output hd φ hφ hlam σ (fun j => x j + σ (rowShift h (b j))) y ?_ u hu
  intro j a d
  rw [h₃]
  exact column_output h hh (columnShift lam h) (fun _ => rfl) σ (x j) (y j)
    (r j) (b j) (hb j).symm (hx j) (hy j) a d

/-- **Divisibility for translated output rectangles.** Let the selected output rectangles have
widths `b j + 1`, and put `m = ∑ (b j + 1)`. Let the shifts `c j` have pairwise zero products,
including their squares. Assume the following.

* A polynomial in the slots that vanishes on all tests also vanishes in the algebra of the
  rectangles after each abscissa is shifted by `c j` (`ht`).
* The selected input row relations specialize to powers of the ordinate times polynomials `f i` and
  `g i` in the abscissa.
* Each `c j` annihilates the difference between the product of all `f i` and `g i` and `X ^ m`.
* The Littlewood–Richardson coefficient of the index partitions is nonzero.

Then `X ^ m` divides the difference between the product of all `f i` and `g i` and the product of
the shifted output rows `(X - c j) ^ (b j + 1)`. The ring `S` may be any commutative ring that
receives a map from `ℚ`. -/
theorem order_of_row_tests {R K S : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [Field K] [CommRing S]
    (tests : Set (Tuple k R K)) (φ : R →+* S) (ι : ℚ →+* S)
    (α β γ : YoungDiagram) (hα : α.length ≤ k) (hβ : β.length ≤ k)
    (hγ : γ.length ≤ k) (hlr : lrCoeff α β γ ≠ 0)
    (b : Fin k → ℕ) (c : Fin k → S)
    (ht : let π := project S b (rows k γ)
          let σ := π.comp (scalars k S)
          ∀ u : Slots k R, (∀ p ∈ tests, p.value u = 0) →
            eval₂Hom (eval₂Hom (σ.comp φ) (fun j => π (C (X j))))
              (fun j => π (X j) + σ (c j)) u = 0)
    (F G : Fin k → Polynomial (Polynomial R)) (hv : ValidTests tests F G)
    (f g : Fin k → Polynomial S)
    (hf : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (F i) =
      Polynomial.monomial (rows k α i) (f i))
    (hg : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (G i) =
      Polynomial.monomial (rows k β i) (g i))
    (hc : ∀ i j, c i * c j = 0)
    (hp : ∀ i, c i • ((∏ j, f j) * ∏ j, g j) =
      c i • (Polynomial.X ^ (∑ j, (b j + 1)) : Polynomial S)) :
    Polynomial.X ^ (∑ j, (b j + 1)) ∣ (∏ j, f j) * (∏ j, g j) -
      ∏ j, (Polynomial.X - Polynomial.C (c j)) ^ (b j + 1) := by
  let π := project S b (rows k γ)
  refine shifted_order (π.comp (scalars k S)) (fun j => π (X j)) b
    (project_X_pow b (rows k γ)) (π (C (MvPolynomial.map ι (schurNumerator k α β))))
    ?_ c hc ((∏ j, f j) * ∏ j, g j) hp ?_
  · intro a ha
    rw [RingHom.comp_apply] at ha
    exact project_detects ι b α β γ hγ hlr a ha
  exact shifted_row_divisibility tests φ ι α β γ hα hβ b c ht F G hv f g hf hg

set_option maxHeartbeats 240000 in
/-- **Equation (4) on the union.** Let `φ` be a point of the union over the dual numbers whose
first-order part moves the columns of `μ`, `ν` and `λ` with partial sums `f`, `g` and `h`. Assume
the graph density property, and let a tight Horn inequality with positive index coefficient select
rows of the three diagrams. Then the sum of `f` over the lengths of the selected rows of `μ`, plus
the sum of `g` over those of `ν`, equals the sum of `h` over those of `λ`. -/
theorem column_balance_of_union (hd : GraphDensity μ ν lam)
    (φ : Horn.Ambient μ ν lam →+* DualNumber ℂ)
    (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ)
    (hi : Indices k lam.length α β γ) (he : width k lam γ = width k μ α + width k ν β)
    (f g h : ℕ → ℂ) (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0)
    (h₁ : φ ∘ first μ ν lam =
      (fun q => TrivSqZeroExt.inr (columnShift μ f q) : ChartVar μ → DualNumber ℂ))
    (h₂ : φ ∘ second μ ν lam =
      (fun q => TrivSqZeroExt.inr (columnShift ν g q) : ChartVar ν → DualNumber ℂ))
    (h₃ : φ ∘ output μ ν lam =
      (fun q => TrivSqZeroExt.inr (columnShift lam h q) : ChartVar lam → DualNumber ℂ)) :
    (∑ i : Fin k, f (μ.rowLen (rows k α i))) + (∑ i : Fin k, g (ν.rowLen (rows k β i))) =
      ∑ i : Fin k, h (lam.rowLen (rows k γ i)) := by
  obtain ⟨hk, hn, hα, hβ, hγ, _, _, hK, hlr⟩ := hi
  have hlam : (0, 0) ∈ lam.cells := YoungDiagram.mem_iff_lt_colLen.mpr (hk.trans hn)
  let b := fun j => lam.rowLen (rows k γ j) - 1
  have hb (j : Fin k) : b j + 1 = lam.rowLen (rows k γ j) :=
    Nat.sub_add_cancel (YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (hK j)))
  let π := project (DualNumber ℂ) b (rows k γ)
  let σ := π.comp (scalars k (DualNumber ℂ))
  let ι := algebraMap ℚ (DualNumber ℂ)
  let c := fun j => rowShift h (b j)
  have htest := detects_shifted hd φ hφ hlam h hh h₃ b (rows k γ) hb σ
    (fun j => π (X j)) (fun j => π (C (X j))) (project_X_pow b (rows k γ))
    (project_Y_pow b (rows k γ))
  obtain ⟨F,hF⟩ := column_rows f hf (columnShift μ f) (fun _ => rfl)
  obtain ⟨G,hG⟩ := column_rows g hg (columnShift ν g) (fun _ => rfl)
  let U := fun j => F (rows k α j)
  let V := fun j => G (rows k β j)
  have hdeg : (∑ j, (b j + 1)) =
      (∑ j, (U j).natDegree) + ∑ j, (V j).natDegree := by
    simp only [hb, U, V, fun i => (hF i).2.1, fun i => (hG i).2.1]
    exact he
  have hU (j) : (U j).map reduceDual = Polynomial.X ^ (U j).natDegree := by
    rw [show (U j).natDegree = _ from (hF (rows k α j)).2.1]
    exact reduceDual_row (hF _).2.2.2
  have hV (j) : (V j).map reduceDual = Polynomial.X ^ (V j).natDegree := by
    rw [show (V j).natDegree = _ from (hG (rows k β j)).2.1]
    exact reduceDual_row (hG _).2.2.2
  have hc (i j) : c i * c j = 0 := TrivSqZeroExt.inr_mul_inr ℂ _ _
  have hp (i) : c i • ((∏ j, U j) * ∏ j, V j) =
      c i • (Polynomial.X ^ (∑ j, (b j + 1)) : Polynomial (DualNumber ℂ)) :=
    smul_input_rows U V hU hV hdeg (h (b i + 1) / ((b i : ℂ) + 1))
  have horder := order_of_row_tests _ φ ι α β γ hα hβ hγ hlr.ne' b c htest _ _
    (valid_row_tests μ ν lam (rows k α) (rows k β)) U V
    (fun i => by rw [map_rowRelation, h₁]; exact (hF _).2.2.2)
    (fun i => by rw [map_rowRelation, h₂]; exact (hG _).2.2.2) hc hp
  have heq := sum_nextCoeff_shifted U V (fun _ => (hF _).1) (fun _ => (hG _).1) b h hdeg horder
  simp only [U, V, hb, fun i => (hF i).2.2.1, fun i => (hG i).2.2.1,
    Finset.sum_neg_distrib, ← neg_add, neg_inj] at heq
  apply TrivSqZeroExt.inr_injective (R := ℂ)
  rw [TrivSqZeroExt.inr_add, TrivSqZeroExt.inr_sum, TrivSqZeroExt.inr_sum, TrivSqZeroExt.inr_sum]
  exact heq

/-- At a terminal triple, let a tight Horn inequality with positive index coefficient select rows of
the three diagrams. The identity of `column_balance_of_union` holds for every motion of the columns
in which the total velocities of the two inputs sum to that of the output. -/
theorem Triple.terminal.triple_balance (ht : Triple.terminal (μ,ν,lam))
    (hi : Indices k lam.length α β γ) (he : width k lam γ = width k μ α + width k ν β)
    (f g h : ℕ → ℂ) (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0)
    (htot : columnTotal μ f + columnTotal ν g = columnTotal lam h) :
    (∑ i : Fin k, f (μ.rowLen (rows k α i))) + (∑ i : Fin k, g (ν.rowLen (rows k β i))) =
      ∑ i : Fin k, h (lam.rowLen (rows k γ i)) := by
  let D := tripleColumnTest μ ν lam f g h hf hg hh htot
  apply column_balance_of_union (graphDensity ht.2.1) (dualAt D.direction)
    (dualAt_union ht.2.2.1 (ht.2.2.2 D)) hi he f g h hf hg hh
  · funext i
    rw [Function.comp_apply, first, dualAt_X]
    rfl
  · funext i
    rw [Function.comp_apply, second, dualAt_X]
    rfl
  · funext i
    rw [Function.comp_apply, output, dualAt_X]
    rfl

end UnionCorr.KTT
