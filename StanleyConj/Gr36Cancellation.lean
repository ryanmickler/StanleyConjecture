import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Cancelling polynomial pivot blocks in a free resolution

At level n, q selects rows hit by the incoming pivot block. The map u
includes the corresponding source columns after inverting that block, so
q d u is the identity. In the remaining coordinates p and i are projection
and inclusion. The formula for the smaller differential is the Schur
complement. The proof uses actual polynomial maps and works over any
commutative ring. A separate rank calculation over the residue field
suffices for minimality once these splittings have been supplied.
-/

noncomputable section

namespace Gr36
namespace Cancellation

variable {R : Type} [CommRing R] {F H V : ℕ → Type}

/-- Pivot rows V n and remaining generators H n in the free term F n.
The columns u n span the outgoing pivot coordinates at level n+1.
The normalization is an identity over the full coefficient ring. -/
structure Blocks (R : Type) [CommRing R] (F H V : ℕ → Type) where
  d : ∀ n, (F (n+1) → R) →ₗ[R] (F n → R)
  q : ∀ n, (F n → R) →ₗ[R] (V n → R)
  u : ∀ n, (V n → R) →ₗ[R] (F (n+1) → R)
  p : ∀ n, (F n → R) →ₗ[R] (H n → R)
  i : ∀ n, (H n → R) →ₗ[R] (F n → R)
  pivot : ∀ n x, q n (d n (u n x)) = x
  qi : ∀ n x, q n (i n x) = 0
  pi : ∀ n x, p n (i n x) = x
  qu : ∀ n x, q (n+1) (u n x) = 0
  pu : ∀ n x, p (n+1) (u n x) = 0
  split_zero : ∀ x, q 0 x = 0 → p 0 x = 0 → x = 0
  split_succ : ∀ n x, q (n+1) x = 0 → p (n+1) x = 0 → ∃ y, x = u n y

namespace Blocks

variable (B : Blocks R F H V)

/-- Eliminate pivot rows by subtracting boundaries with the same row values. -/
def clearRows (n : ℕ) : (F n → R) →ₗ[R] (F n → R) :=
  LinearMap.id - (B.d n).comp ((B.u n).comp (B.q n))

/-- The projection onto remaining generators after eliminating the pivot rows. -/
def project (n : ℕ) := (B.p n).comp (B.clearRows n)

/-- The reduced differential is the Schur complement of the pivot block. -/
def reduced (n : ℕ) := (B.project n).comp ((B.d n).comp (B.i (n+1)))

/-- The projection subtracts the pivot contribution before selecting rows. -/
theorem project_apply (n : ℕ) (x : F n → R) :
    B.project n x = B.p n (x - B.d n (B.u n (B.q n x))) := rfl

/-- Pivot elimination sets all selected rows to zero. -/
theorem q_clear (n : ℕ) (x : F n → R) : B.q n (B.clearRows n x) = 0 := by
  simp [clearRows, B.pivot]

/-- Inclusion of the remaining generators is a right inverse to projection. -/
theorem project_i (n : ℕ) (x : H n → R) : B.project n (B.i n x) = x := by
  simp [project_apply, B.qi, B.pi]

/-- The normalized columns are killed by projection in the source. -/
theorem project_u (n : ℕ) (x : V n → R) : B.project (n+1) (B.u n x) = 0 := by
  simp [project_apply, B.qu, B.pu]

/-- A boundary from a normalized column projects to zero. -/
theorem project_du (n : ℕ) (x : V n → R) : B.project n (B.d n (B.u n x)) = 0 := by
  simp [project_apply, B.pivot]

/-- The original maps form a complex if they are exact at every positive term. -/
private theorem square_zero
    (h : ∀ n, LinearMap.range (B.d (n+1)) = LinearMap.ker (B.d n)) (n : ℕ) (x : F (n+2) → R) :
    B.d n (B.d (n+1) x) = 0 := by
  rw [← LinearMap.mem_ker, ← h n]
  exact ⟨x, rfl⟩

/-- Projection commutes with the differentials. The difference between a
cleared vector and its retained coordinates lies in the outgoing pivot columns. -/
theorem project_chain
    (h : ∀ n, LinearMap.range (B.d (n+1)) = LinearMap.ker (B.d n))
    (n : ℕ) (x : F (n+1) → R) :
    B.project n (B.d n x) = B.reduced n (B.project (n+1) x) := by
  obtain ⟨y, hy⟩ := B.split_succ n
    (B.clearRows (n+1) x - B.i (n+1) (B.project (n+1) x))
    (by rw [map_sub, B.q_clear, B.qi, sub_zero])
    (by rw [map_sub, B.pi]; exact sub_self _)
  have he := congrArg (fun a => B.project n (B.d n a)) hy
  simp only [map_sub, B.project_du, clearRows, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, B.square_zero h, sub_zero] at he
  exact sub_eq_zero.mp he

/-- A reduced cycle lifts to an actual cycle by correcting the retained
coordinates with the normalized pivot columns. -/
theorem lift_cycle
    (h : ∀ n, LinearMap.range (B.d (n+1)) = LinearMap.ker (B.d n))
    (n : ℕ) {x : H (n+1) → R} (hx : B.reduced n x = 0) :
    ∃ y, B.d n y = 0 ∧ B.project (n+1) y = x := by
  let a := B.d n (B.i (n+1) x)
  let y := B.i (n+1) x - B.u n (B.q n a)
  have he : B.d n y = B.clearRows n a := map_sub _ _ _
  refine ⟨y, ?_, ?_⟩
  · cases n with
    | zero =>
      rw [he]
      exact B.split_zero _ (B.q_clear _ _) hx
    | succ m =>
      obtain ⟨v, hv⟩ := B.split_succ m _ (B.q_clear _ a) hx
      have hz := B.square_zero h m y
      rw [he, hv] at hz
      have hv0 : v = 0 := by rw [← B.pivot m v, hz, map_zero]
      rw [he, hv, hv0, map_zero]
  · simp [y, B.project_i, B.project_u]

/-- Exactness in all positive degrees is preserved by the explicit block
cancellation. No dimensions or Euler identities enter the proof. -/
theorem exact
    (h : ∀ n, LinearMap.range (B.d (n+1)) = LinearMap.ker (B.d n)) (n : ℕ) :
    LinearMap.range (B.reduced (n+1)) = LinearMap.ker (B.reduced n) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    change B.reduced n (B.project (n+1) (B.d (n+1) (B.i (n+2) y))) = 0
    rw [← B.project_chain h, B.square_zero h, map_zero]
  · intro hx
    obtain ⟨y, hy, hy'⟩ := B.lift_cycle h n hx
    rw [← LinearMap.mem_ker, ← h] at hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨B.project (n+2) v, (B.project_chain h (n+1) v).symm.trans hy'⟩

variable {M : Type} [AddCommGroup M] [Module R M]
variable (ε : (F 0 → R) →ₗ[R] M)

/-- Projection preserves augmentation classes if the original row presents M. -/
theorem aug_project (h : LinearMap.range (B.d 0) = LinearMap.ker ε) (x : F 0 → R) :
    ε (B.i 0 (B.project 0 x)) = ε x := by
  have he := B.split_zero (B.clearRows 0 x - B.i 0 (B.project 0 x))
    (by rw [map_sub, B.q_clear, B.qi, sub_zero])
    (by rw [map_sub, B.pi]; exact sub_self _)
  rw [← sub_eq_zero.mp he]
  change ε (x - B.d 0 _) = _
  have hz (v) : ε (B.d 0 v) = 0 := by
    rw [← LinearMap.mem_ker, ← h]
    exact ⟨v, rfl⟩
  rw [map_sub, hz, sub_zero]

/-- The reduced augmentation is still surjective. -/
theorem onto (h : LinearMap.range (B.d 0) = LinearMap.ker ε) (hs : Function.Surjective ε) :
    Function.Surjective (ε.comp (B.i 0)) := by
  intro m
  obtain ⟨x, rfl⟩ := hs m
  exact ⟨B.project 0 x, B.aug_project ε h x⟩

/-- Exactness of the presentation is preserved under cancellation. -/
theorem exact_zero
    (h : ∀ n, LinearMap.range (B.d (n+1)) = LinearMap.ker (B.d n))
    (h0 : LinearMap.range (B.d 0) = LinearMap.ker ε) :
    LinearMap.range (B.reduced 0) = LinearMap.ker (ε.comp (B.i 0)) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · rintro ⟨y, rfl⟩
    change ε (B.i 0 (B.project 0 (B.d 0 (B.i 1 y)))) = 0
    rw [B.aug_project ε h0, ← LinearMap.mem_ker, ← h0]
    exact ⟨_, rfl⟩
  · intro hx
    rw [← LinearMap.mem_ker, ← h0] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨B.project 1 v, by rw [← B.project_chain h, hv, B.project_i]⟩

end Blocks

open MvPolynomial

variable {σ K I J : Type} [Field K]

/-- Evaluation of a polynomial vector at the homogeneous maximal ideal. -/
def origin (x : I → MvPolynomial σ K) (i : I) : K := constantCoeff (x i)

/-- Reduction of a free-module map to a linear map over the coefficient field. -/
def residue (f : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K)) :
    (I → K) →ₗ[K] (J → K) where
  toFun v := origin (f (fun i => C (v i)))
  map_add' x y := by
    have he : (fun i => (C ((x + y) i) : MvPolynomial σ K)) =
        (fun i => C (x i)) + (fun i => C (y i)) := by ext1 i; simp
    rw [he, map_add]
    ext j
    simp [origin]
  map_smul' a x := by
    have he : (fun i => (C ((a • x) i) : MvPolynomial σ K)) =
        (C a : MvPolynomial σ K) • (fun i => (C (x i) : MvPolynomial σ K)) := by ext1 i; simp
    rw [he, map_smul]
    ext j
    simp [origin]

/-- Evaluation commutes with every polynomial-linear map on a finite
free source. The proof expands a vector in the coordinate basis. -/
theorem residue_origin [Fintype I]
    (f : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K))
    (x : I → MvPolynomial σ K) : residue f (origin x) = origin (f x) := by
  classical
  have he (v : I → MvPolynomial σ K) :
      v = ∑ i, v i • (Pi.single i 1 : I → MvPolynomial σ K) := by
    ext1 j
    simp [Finset.sum_apply, Pi.single_apply]
  ext j
  change constantCoeff (f (fun i => C (origin x i)) j) = constantCoeff (f x j)
  conv_lhs => rw [he (fun i => C (origin x i))]
  conv_rhs => rw [he x]
  simp [map_sum, Finset.sum_apply, origin]

/-- Evaluation preserves subtraction. -/
theorem origin_sub (x y : I → MvPolynomial σ K) :
    origin (x - y) = origin x - origin y := by
  ext j
  simp [origin]

namespace Blocks

variable (B : Blocks (MvPolynomial σ K) F H V)
variable [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]

/-- In the residue field the normalized pivot columns are independent. -/
theorem pivot_residue (n : ℕ) (v : V n → K) :
    residue (B.q n) (residue (B.d n) (residue (B.u n) v)) = v := by
  let x (i : V n) : MvPolynomial σ K := C (v i)
  have he : v = origin x := by ext i; simp [x, origin]
  conv_lhs => rw [he]
  rw [residue_origin, residue_origin, residue_origin, B.pivot, ← he]

/-- If the residue rank is at most the number of pivot columns, the columns
already span the residue image. The inverse block supplies the lower bound. -/
theorem residue_image (n : ℕ)
    (hr : Module.finrank K (LinearMap.range (residue (B.d n))) ≤ Fintype.card (V n)) :
    LinearMap.range ((residue (B.d n)).comp (residue (B.u n))) =
      LinearMap.range (residue (B.d n)) := by
  have hinj : Function.Injective ((residue (B.d n)).comp (residue (B.u n))) :=
    Function.LeftInverse.injective (g := residue (B.q n)) (B.pivot_residue n)
  apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  exact hr

/-- Maximal residue pivots make the reduced differential minimal. Every
entry vanishes at the origin, even if the polynomial terms have many degrees. -/
theorem minimal (n : ℕ)
    (hr : Module.finrank K (LinearMap.range (residue (B.d n))) ≤ Fintype.card (V n))
    (x : H (n+1) → MvPolynomial σ K) : origin (B.reduced n x) = 0 := by
  let y := B.i (n+1) x
  have hy : origin (B.d n y) ∈ LinearMap.range (residue (B.d n)) :=
    ⟨origin y, residue_origin _ _⟩
  rw [← B.residue_image n hr] at hy
  obtain ⟨v, hv⟩ := hy
  rw [LinearMap.comp_apply] at hv
  change origin (B.project n (B.d n y)) = 0
  rw [project_apply, ← residue_origin, origin_sub, ← residue_origin (B.d n) (B.u n _),
    ← residue_origin (B.u n), ← residue_origin (B.q n), ← hv, B.pivot_residue,
    sub_self, map_zero]

end Blocks

variable {W : Type} [AddCommGroup W] (w : σ → W)

/-- A polynomial vector of total weight m in a basis with shifts s. -/
def Piece (s : I → W) (x : I → MvPolynomial σ K) (m : W) : Prop :=
  ∀ i, IsWeightedHomogeneous w (x i) (m - s i)

/-- A homogeneous polynomial-linear map of degree zero between shifted bases. -/
def Graded (s : I → W) (t : J → W)
    (f : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K)) : Prop :=
  ∀ m x, Piece w s x m → Piece w t (f x) m

/-- To check preservation of every homogeneous piece, it suffices to check
the shifted weights of the finitely many entries in the matrix. -/
theorem graded_of_columns [Fintype I] [DecidableEq I]
    (s : I → W) (t : J → W)
    (f : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K))
    (h : ∀ i j, IsWeightedHomogeneous w (f (Pi.single i 1) j) (s i - t j)) :
    Graded w s t f := by
  intro m x hx j
  have he : x = ∑ i, x i • (Pi.single i 1 : I → MvPolynomial σ K) := by
    ext1 k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, Finset.sum_apply]
  refine IsWeightedHomogeneous.sum _ _ _ (fun i _ => ?_)
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul, sub_add_sub_cancel] using (hx i).mul (h i j)

namespace Blocks

variable (B : Blocks (MvPolynomial σ K) F H V)

/-- Homogeneous maps and coordinate splittings in all three sets of shifts.
The pivot shifts for u n refer to the selected rows in F n. -/
structure Homogeneous (s : ∀ n, F n → W) (t : ∀ n, H n → W) (v : ∀ n, V n → W) : Prop where
  d : ∀ n, Graded w (s (n+1)) (s n) (B.d n)
  q : ∀ n, Graded w (s n) (v n) (B.q n)
  u : ∀ n, Graded w (v n) (s (n+1)) (B.u n)
  p : ∀ n, Graded w (s n) (t n) (B.p n)
  i : ∀ n, Graded w (t n) (s n) (B.i n)

/-- Homogeneous pivot cancellation respects the specified shifts of the
retained basis, hence it preserves a grading that records several tori. -/
theorem graded {s : ∀ n, F n → W} {t : ∀ n, H n → W} {v : ∀ n, V n → W}
    (h : B.Homogeneous w s t v) (n : ℕ) :
    Graded w (t (n+1)) (t n) (B.reduced n) := by
  intro m x hx
  have hy := h.d n m _ (h.i (n+1) m _ hx)
  have hz := h.d n m _ (h.u n m _ (h.q n m _ hy))
  exact h.p n m _ (fun j => (hy j).sub (hz j))

end Blocks
end Cancellation

end Gr36
