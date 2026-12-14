import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Cancelling invertible pivot blocks in a free resolution

This module proves that removing pairs of basis vectors joined by an invertible block of the
differentials preserves exactness, the augmentation and gradings. Over a polynomial ring the
result is minimal when the removed blocks reach the rank of each differential at the origin. It
is the passage from the raw resolution to the minimal one in
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §3 (the formula for d_red),
and §4.
Exactness and the augmentation are treated over any commutative ring.

**Setting** (`Gr36.Cancellation.Blocks`). Let F_n be free modules over a commutative ring R,
with bases indexed by sets (`F n`) and maps d_n : F_{n+1} → F_n. For each n there are index sets
V_n (`V n`), for the pivot pairs of d_n, and H_n (`H n`), for the retained basis of F_n, and maps
* q_n : F_n → R^{V_n}, reading the pivot rows of d_n;
* u_n : R^{V_n} → F_{n+1}, giving the pivot columns of d_n, normalized so that
  q_n ∘ d_n ∘ u_n = id;
* p_n : F_n → R^{H_n} and i_n : R^{H_n} → F_n, projection to and inclusion of the retained
  coordinates, with p_n ∘ i_n = id.
In addition q_n ∘ i_n = 0, q_{n+1} ∘ u_n = 0 and p_{n+1} ∘ u_n = 0; a vector of F_0 with zero
pivot rows and zero retained coordinates is zero; and such a vector of F_{n+1} lies in the image
of u_n. The projection after clearing the pivot rows and the reduced differential, the Schur
complement of the pivot block, are

  π_n := p_n ∘ (1 − d_n ∘ u_n ∘ q_n) : F_n → R^{H_n},
  d'_n := π_n ∘ d_n ∘ i_{n+1} : R^{H_{n+1}} → R^{H_n}.

**Main results.**
* `Gr36.Cancellation.Blocks.exact`: if the sequence (d_n) is exact at every positive term, so
  is (d'_n).
* `Gr36.Cancellation.Blocks.onto` and `Gr36.Cancellation.Blocks.exact_zero`: if an augmentation
  ε : F_0 → M is surjective with kernel the image of d_0, then ε ∘ i_0 is surjective, and, if (d_n)
  is also exact at every positive term, the kernel of ε ∘ i_0 is the image of d'_0.
* `Gr36.Cancellation.Blocks.minimal`: over a polynomial ring K[x] over a field, if the rank of
  d_n at the origin is at most the number of pivot pairs of d_n, then every entry of d'_n
  vanishes at the origin.
* `Gr36.Cancellation.Blocks.graded`: if all maps are homogeneous of degree zero for gradings with
  values in an abelian group W, so is d'_n.

**Sources.** `plucker_resolution.md`, §3, and
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §3 "Pivot cancellation
and the statement to be proved". The proofs use no external input.
-/

noncomputable section

namespace Gr36
namespace Cancellation

variable {R : Type} [CommRing R] {F H V : ℕ → Type}

/-- Pivot data for cancellation in free modules F_n with maps d_n : F_{n+1} → F_n.
The map q_n reads the pivot rows of d_n in F_n, and u_n gives the pivot columns of d_n in
F_{n+1}, normalized by q_n ∘ d_n ∘ u_n = id (`pivot`). The maps p_n and i_n are projection to
and inclusion of the retained coordinates H_n, with p_n ∘ i_n = id (`pi`). The remaining fields
say that i_n has zero pivot rows (`qi`), that u_n has zero pivot rows of d_{n+1} and zero
retained coordinates (`qu`, `pu`), that a vector of F_0 with zero pivot rows and zero retained
coordinates is zero (`split_zero`), and that such a vector of F_{n+1} lies in the image of u_n
(`split_succ`). The normalization holds over R, not only at the origin. -/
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

/-- The map x ↦ x − d_n(u_n(q_n x)) on F_n, which subtracts a boundary with the same pivot rows
as x. -/
def clearRows (n : ℕ) : (F n → R) →ₗ[R] (F n → R) :=
  LinearMap.id - (B.d n).comp ((B.u n).comp (B.q n))

/-- The projection π_n := p_n ∘ (1 − d_n ∘ u_n ∘ q_n) of F_n to the retained coordinates, after
the pivot rows are cleared. -/
def project (n : ℕ) := (B.p n).comp (B.clearRows n)

/-- The reduced differential d'_n : R^{H_{n+1}} → R^{H_n}, the Schur complement
p_n ∘ (1 − d_n ∘ u_n ∘ q_n) ∘ d_n ∘ i_{n+1} of the pivot block. -/
def reduced (n : ℕ) := (B.project n).comp ((B.d n).comp (B.i (n+1)))

/-- π_n(x) = p_n(x − d_n(u_n(q_n x))). -/
theorem project_apply (n : ℕ) (x : F n → R) :
    B.project n x = B.p n (x - B.d n (B.u n (B.q n x))) := rfl

/-- After the map x ↦ x − d_n(u_n(q_n x)), all pivot rows of d_n vanish. -/
theorem q_clear (n : ℕ) (x : F n → R) : B.q n (B.clearRows n x) = 0 := by
  simp [clearRows, B.pivot]

/-- π_n(i_n x) = x. -/
theorem project_i (n : ℕ) (x : H n → R) : B.project n (B.i n x) = x := by
  simp [project_apply, B.qi, B.pi]

/-- The projection π_{n+1} vanishes on the pivot columns u_n v. -/
theorem project_u (n : ℕ) (x : V n → R) : B.project (n+1) (B.u n x) = 0 := by
  simp [project_apply, B.qu, B.pu]

/-- The projection π_n vanishes on the boundaries d_n(u_n v) of the pivot columns. -/
theorem project_du (n : ℕ) (x : V n → R) : B.project n (B.d n (B.u n x)) = 0 := by
  simp [project_apply, B.pivot]

/-- If the sequence (d_n) is exact at every positive term, then d_n ∘ d_{n+1} = 0. -/
private theorem square_zero
    (h : ∀ n, LinearMap.range (B.d (n+1)) = LinearMap.ker (B.d n)) (n : ℕ) (x : F (n+2) → R) :
    B.d n (B.d (n+1) x) = 0 := by
  rw [← LinearMap.mem_ker, ← h n]
  exact ⟨x, rfl⟩

/-- If the sequence (d_n) is exact at every positive term, the projections form a chain map:
π_n(d_n x) = d'_n(π_{n+1} x). The cleared vector minus the
inclusion of its retained coordinates lies in the image of u_n, whose boundaries project to
zero. -/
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

/-- If the sequence (d_n) is exact at every positive term, every x with d'_n x = 0 is of the form
π_{n+1}(y) for some y with d_n y = 0. Take y = i_{n+1} x − u_n(q_n(d_n(i_{n+1} x))). Its image
d_n y has zero pivot rows and zero retained coordinates. For n = 0 this makes it zero. For
n = m + 1 it equals u_m v with d_m(u_m v) = 0, so v = q_m(d_m(u_m v)) = 0. -/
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

/-- Cancellation preserves exactness: if the sequence (d_n) is exact at every positive term, then
the image of d'_{n+1} is the kernel of d'_n for every n. The proof uses `project_chain` and
`lift_cycle`. No dimension count or Euler characteristic enters. -/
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

/-- If ε : F_0 → M has kernel the image of d_0, then ε(i_0(π_0 x)) = ε(x) for every x in
F_0. -/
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

/-- If ε is surjective with kernel the image of d_0, then ε ∘ i_0 is surjective. -/
theorem onto (h : LinearMap.range (B.d 0) = LinearMap.ker ε) (hs : Function.Surjective ε) :
    Function.Surjective (ε.comp (B.i 0)) := by
  intro m
  obtain ⟨x, rfl⟩ := hs m
  exact ⟨B.project 0 x, B.aug_project ε h x⟩

/-- If the sequence (d_n) is exact at every positive term and ε has kernel the image of d_0, then
the image of d'_0 is the kernel of ε ∘ i_0. -/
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

/-- The value of a polynomial vector at the origin: the constant term of each entry. -/
def origin (x : I → MvPolynomial σ K) (i : I) : K := constantCoeff (x i)

/-- The fibre at the origin of a K[x]-linear map f : K[x]^I → K[x]^J: the K-linear map
K^I → K^J sending a vector of constants v to the value of f(v) at the origin. -/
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

/-- On a free module of finite rank, evaluation at the origin commutes with every K[x]-linear map:
the fibre of f at the origin, applied to the value of x, is the value of f(x). -/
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

/-- The value of x − y at the origin is the difference of the values. -/
theorem origin_sub (x y : I → MvPolynomial σ K) :
    origin (x - y) = origin x - origin y := by
  ext j
  simp [origin]

namespace Blocks

variable (B : Blocks (MvPolynomial σ K) F H V)
variable [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]

/-- The normalization holds at the origin: the composite of the fibres of q_n, d_n and u_n is the
identity. -/
theorem pivot_residue (n : ℕ) (v : V n → K) :
    residue (B.q n) (residue (B.d n) (residue (B.u n) v)) = v := by
  let x (i : V n) : MvPolynomial σ K := C (v i)
  have he : v = origin x := by ext i; simp [x, origin]
  conv_lhs => rw [he]
  rw [residue_origin, residue_origin, residue_origin, B.pivot, ← he]

/-- If the rank of d_n at the origin is at most the number of pivot pairs |V_n|, then at the
origin the pivot columns span the image: the fibres of d_n ∘ u_n and of d_n have the same image.
The fibre of d_n ∘ u_n is injective by `pivot_residue`, which gives the opposite bound. -/
theorem residue_image (n : ℕ)
    (hr : Module.finrank K (LinearMap.range (residue (B.d n))) ≤ Fintype.card (V n)) :
    LinearMap.range ((residue (B.d n)).comp (residue (B.u n))) =
      LinearMap.range (residue (B.d n)) := by
  have hinj : Function.Injective ((residue (B.d n)).comp (residue (B.u n))) :=
    Function.LeftInverse.injective (g := residue (B.q n)) (B.pivot_residue n)
  apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  exact hr

/-- Over K[x], if the rank of d_n at the origin is at most |V_n|, then every entry of the reduced
differential d'_n vanishes at the origin. The entries need not be homogeneous. -/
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

/-- The polynomial vector x, in a basis with shifts s, has total weight m: its i-th entry is
weighted homogeneous of weight m − s_i for the variable weights w. -/
def Piece (s : I → W) (x : I → MvPolynomial σ K) (m : W) : Prop :=
  ∀ i, IsWeightedHomogeneous w (x i) (m - s i)

/-- The map f, from the free module with shifts s to the free module with shifts t, is
homogeneous of degree zero: it sends vectors of total weight m to vectors of total weight m,
for every m. -/
def Graded (s : I → W) (t : J → W)
    (f : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K)) : Prop :=
  ∀ m x, Piece w s x m → Piece w t (f x) m

/-- A K[x]-linear map on a free module of finite rank is homogeneous of degree zero if each matrix
entry f(e_i)_j is weighted homogeneous of weight s_i − t_j. -/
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

/-- All maps of the pivot data are homogeneous of degree zero, for shifts s_n on F_n, t_n on the
retained coordinates H_n and v_n on the pivot coordinates V_n. The shifts v_n serve both for
the pivot rows read by q_n in F_n and for the source of u_n. -/
structure Homogeneous (s : ∀ n, F n → W) (t : ∀ n, H n → W) (v : ∀ n, V n → W) : Prop where
  d : ∀ n, Graded w (s (n+1)) (s n) (B.d n)
  q : ∀ n, Graded w (s n) (v n) (B.q n)
  u : ∀ n, Graded w (v n) (s (n+1)) (B.u n)
  p : ∀ n, Graded w (s n) (t n) (B.p n)
  i : ∀ n, Graded w (t n) (s n) (B.i n)

/-- If the pivot data are homogeneous of degree zero, so is the reduced differential d'_n, for the
retained shifts t. Since W is any abelian group, this covers a grading by the ordinary degree
and several torus weights at once. -/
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
