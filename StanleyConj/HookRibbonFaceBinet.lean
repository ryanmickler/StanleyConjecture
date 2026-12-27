import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Finite Cauchy–Binet for truncated alternants

Codex, `bdd_hook_circular.md` §3 (7), commit 52e4bc7. Expanding first
over injections and then grouping by image gives the finite Cauchy–Binet
formula over a commutative ring. The two alternants use the same
enumeration of each set of exponents.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix Function

variable {p : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The determinant expansion of a rectangular product over all choices
of the middle index. Repeated choices give equal columns and vanish. -/
theorem det_mul_injections (A : Matrix (Fin p) ι R) (B : Matrix ι (Fin p) R) :
    (A * B).det = ∑ f : Fin p → ι with Injective f,
      (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  calc
    _ = ∑ f : Fin p → ι, (A.submatrix id f).det * ∏ i, B (f i) i := by
      simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
        prod_mul_distrib, submatrix_apply, id_eq, sum_mul, mul_assoc]
      rw [sum_comm]
    _ = _ := by
      refine (sum_subset (filter_subset _ _) fun f hf hn => ?_).symm
      have hn' : ¬Injective f := fun h => hn (mem_filter.mpr ⟨hf, h⟩)
      unfold Injective at hn'
      push Not at hn'
      obtain ⟨i, j, hij, hne⟩ := hn'
      rw [det_zero_of_column_eq hne (by intro k; simp [hij]), zero_mul]

/-- A common order for the two minors indexed by a set of size `p`. -/
def minorIndex (S : ↥((univ : Finset ι).powersetCard p)) : Fin p → ι :=
  fun i => ((equivFinOfCardEq (mem_powersetCard.mp S.property).2).symm i).val

/-- Cauchy–Binet over an arbitrary commutative ring, with no rank or
cardinality hypotheses on the intermediate finite index type. -/
theorem det_mul_powersetCard (A : Matrix (Fin p) ι R) (B : Matrix ι (Fin p) R) :
    (A * B).det = ∑ S : ↥((univ : Finset ι).powersetCard p),
      (A.submatrix id (minorIndex S)).det * (B.submatrix (minorIndex S) id).det := by
  classical
  let T := (univ : Finset ι).powersetCard p
  have hm : ∀ f ∈ (univ : Finset (Fin p → ι)).filter Injective, univ.image f ∈ T := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hf).2, card_univ, Fintype.card_fin]⟩
  rw [det_mul_injections, ← sum_fiberwise_of_maps_to (g := fun f => univ.image f) hm,
    ← sum_attach]
  refine sum_congr rfl fun S _ => ?_
  let e : Fin p ≃ ↥S.val := (equivFinOfCardEq (mem_powersetCard.mp S.property).2).symm
  have hin : Injective (minorIndex S) := Subtype.val_injective.comp e.injective
  rw [← det_mul, det_mul_injections]
  symm
  refine sum_bij (fun f _ => minorIndex S ∘ f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f hf
    have hi := hin.comp (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
    refine eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact (e (f i)).property
    · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin,
        (mem_powersetCard.mp S.property).2]
  · intro f _ g _ he
    exact funext fun i => hin (congrFun he i)
  · intro g hg
    obtain ⟨hg, he⟩ := mem_filter.mp hg
    have hi := (mem_filter.mp hg).2
    have hmem (i) : g i ∈ S.val := he ▸ mem_image_of_mem g (mem_univ i)
    let f := fun i => e.symm ⟨g i, hmem i⟩
    have hf : minorIndex S ∘ f = g := by
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g i, hmem i⟩)
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, hf⟩
    intro i j hij
    apply hi
    rw [← hf, Function.comp_apply, Function.comp_apply, hij]

/-- For any finite family of separable summands, choosing a set of
indices contributes both alternants and one copy of each weight. -/
theorem det_sum_separable (u v : Fin p → ι → R) (w : ι → R) :
    (Matrix.of fun i j => ∑ h, u i h * (w h * v j h)).det =
      ∑ S : ↥((univ : Finset ι).powersetCard p),
        (∏ k, w (minorIndex S k)) *
          (Matrix.of fun i k => u i (minorIndex S k)).det *
          (Matrix.of fun j k => v j (minorIndex S k)).det := by
  let A := Matrix.of u
  let B := Matrix.of fun h j => w h * v j h
  refine (det_mul_powersetCard A B).trans (sum_congr rfl fun S _ => ?_)
  let V := Matrix.of fun j k => v j (minorIndex S k)
  have he : B.submatrix (minorIndex S) id =
      Matrix.of fun k j => w (minorIndex S k) * V.transpose k j := rfl
  rw [he, det_mul_column, det_transpose]
  change (Matrix.of fun i k => u i (minorIndex S k)).det * (_ * V.det) =
    _ * (Matrix.of fun i k => u i (minorIndex S k)).det * V.det
  ring

open Polynomial

/-- A determinant whose summands are marked by two nonnegative degrees.
For (7), `m` marks equality with `b` and `n` marks strict inequality above it. -/
def markedDet (u v : Fin p → ι → R) (w : ι → R) (m n : ι → ℕ) :
    Polynomial (Polynomial R) :=
  (Matrix.of fun i j => ∑ h, C (C (u i h)) *
    ((C (C (w h) * Polynomial.X ^ n h) * Polynomial.X ^ m h) * C (C (v j h)))).det

/-- Extracting the two marked degrees in the finite Cauchy–Binet sum
selects precisely the subsets with the two prescribed totals. -/
theorem coeff_markedDet (u v : Fin p → ι → R) (w : ι → R) (m n : ι → ℕ) (a : ℕ) :
    ((markedDet u v w m n).coeff 1).coeff a =
      ∑ S : ↥((univ : Finset ι).powersetCard p),
        if (∑ k, m (minorIndex S k)) = 1 ∧ (∑ k, n (minorIndex S k)) = a then
          (∏ k, w (minorIndex S k)) *
            (Matrix.of fun i k => u i (minorIndex S k)).det *
            (Matrix.of fun j k => v j (minorIndex S k)).det
        else 0 := by
  unfold markedDet
  rw [det_sum_separable (fun i h => C (C (u i h))) (fun j h => C (C (v j h)))
    (fun h => C (C (w h) * Polynomial.X ^ n h) * Polynomial.X ^ m h),
    finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun S _ => ?_
  let s := minorIndex S
  let W := ∏ k, w (s k)
  let U := (Matrix.of fun i k => u i (s k)).det
  let V := (Matrix.of fun i k => v i (s k)).det
  let M := ∑ k, m (s k)
  let N := ∑ k, n (s k)
  have hd (z : Fin p → ι → R) : (Matrix.of fun i k => C (C (z i (s k)))).det =
      C (C (Matrix.of fun i k => z i (s k)).det) := by
    rw [RingHom.map_det, RingHom.map_det]
    rfl
  have hw : (∏ k, C (C (w (s k)) * Polynomial.X ^ n (s k)) * Polynomial.X ^ m (s k)) =
      C (C W * Polynomial.X ^ N) * Polynomial.X ^ M := by
    rw [prod_mul_distrib, ← map_prod, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum]
  rw [hd u, hd v, hw]
  have he : (C (C W * Polynomial.X ^ N) * Polynomial.X ^ M) * C (C U) * C (C V) =
      C (C (W * U * V) * Polynomial.X ^ N) * Polynomial.X ^ M := by
    simp only [map_mul]
    ring
  rw [he, coeff_C_mul_X_pow]
  change (if 1 = M then C (W * U * V) * Polynomial.X ^ N else (0 : R[X])).coeff a =
    if M = 1 ∧ N = a then W * U * V else 0
  by_cases hm : M = 1
  · rw [ite_eq_left hm.symm, coeff_C_mul_X_pow]
    simp only [hm, true_and, eq_comm (a := a)]
  · simp [hm, Ne.symm hm]


variable {F : Type*} [Field F]

/-- A finite truncation of the Laurent kernel of (7), on any finite
set of integer exponents. The outer variable marks the exponent `b`. -/
def truncatedSeriesDet (β : F) (b : ℕ) (x z : Fin p → F) (H : Finset ℤ) :
    Polynomial (Polynomial F) :=
  (Matrix.of fun i j => ∑ h : ↥H,
    C (C ((x i * z j) ^ h.val * (if h.val < (b : ℤ) then β ^ (-h.val) else 1)) *
      Polynomial.X ^ (if (b : ℤ) < h.val then 1 else 0 : ℕ)) *
        Polynomial.X ^ (if h.val = (b : ℤ) then 1 else 0 : ℕ)).det

/-- The finite version of the alternant selection in (7). Every selected
set contains `b` once and has `a` entries above `b`. The lower entries
supply exactly the product of the powers `β^(-h)`. With `p=a+b+1`, the
other `b` entries are below `b`. This is an identity at finite truncation. -/
theorem coeff_truncatedSeriesDet (β : F) (a b : ℕ) (x z : Fin p → F) (H : Finset ℤ) :
    ((truncatedSeriesDet β b x z H).coeff 1).coeff a =
      ∑ S : ↥((univ : Finset ↥H).powersetCard p),
        if (∑ k, if (minorIndex S k).val = (b : ℤ) then 1 else 0 : ℕ) = 1 ∧
            (∑ k, if (b : ℤ) < (minorIndex S k).val then 1 else 0 : ℕ) = a then
          (∏ k, if (minorIndex S k).val < (b : ℤ) then β ^ (-(minorIndex S k).val) else 1) *
            (Matrix.of fun i k => x i ^ (minorIndex S k).val).det *
            (Matrix.of fun j k => z j ^ (minorIndex S k).val).det
        else 0 := by
  let w := fun h : ↥H => if h.val < (b : ℤ) then β ^ (-h.val) else 1
  let m : ↥H → ℕ := fun h => if h.val = (b : ℤ) then 1 else 0
  let n : ↥H → ℕ := fun h => if (b : ℤ) < h.val then 1 else 0
  have he : truncatedSeriesDet β b x z H = markedDet
      (fun i (h : ↥H) => x i ^ h.val) (fun j h => z j ^ h.val) w m n := by
    unfold truncatedSeriesDet markedDet
    refine congrArg Matrix.det ?_
    apply Matrix.ext
    intro i j
    simp only [of_apply]
    refine sum_congr rfl fun h _ => ?_
    simp only [mul_zpow, w, m, n, map_mul]
    ring
  rw [he, coeff_markedDet]

end SymFun.HookRibbon.Circular
