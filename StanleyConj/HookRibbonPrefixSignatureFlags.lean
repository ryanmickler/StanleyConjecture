import StanleyConj.HookRibbonPrefixSignaturePriority
import Mathlib.Order.Interval.Finset.Fin

/-!
# Flag diagonals for the prefix family

Section 3 of `prefix_count.md` at `6ea539c`. The diagonal order is
needed only on the generic matrices. A column of a flag minor is the
zero-based position of its row within the chosen subset.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial Matrix
open scoped MonomialOrder

variable {n l a b : ℕ}

/-- In an increasing enumeration the number of labels before the
current label is exactly its position. -/
theorem slot_order (S : Finset (Fin n)) (hs : S.card = l) (h : l ≤ n) (i : Fin l) :
    slot S (S.orderEmbOfFin hs i) = i.castLE h := by
  have e : S.filter (fun r => r.val < (S.orderEmbOfFin hs i).val) =
      (Iio i).image (S.orderEmbOfFin hs) := by
    ext r
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hr,lt⟩
      have mem : r ∈ Set.range (S.orderEmbOfFin hs) := by simpa using hr
      obtain ⟨j,rfl⟩ := mem
      exact ⟨j,mem_Iio.mpr ((S.orderEmbOfFin hs).lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _,(S.orderEmbOfFin hs).strictMono (mem_Iio.mp hj)⟩
  apply Fin.ext
  change before S _ = i.val
  rw [before,e,card_image_of_injective _ (S.orderEmbOfFin hs).injective,Fin.card_Iio]

/-- Exponent of a permutation product in a generic flag determinant. -/
def permPower (s : Bool) (r : Fin l → Fin n) (h : l ≤ n) (σ : Equiv.Perm (Fin l)) :
    Powers n := ∑ i, Finsupp.single (.inl (s,r (σ i),i.castLE h)) 1

/-- For the identity permutation the exponent is the flag of the row set. -/
theorem permPower_id (s : Bool) (S : Finset (Fin n)) (hs : S.card = l) (h : l ≤ n) :
    permPower s (S.orderEmbOfFin hs) h 1 = flag s S := by
  unfold permPower flag
  let r := S.orderEmbOfFin hs
  refine sum_bij (fun i _ => r i) (fun i _ => orderEmbOfFin_mem _ _ _)
    (fun _ _ _ _ e => r.injective e) ?_ ?_
  · intro z hz
    have e : z ∈ Set.range r := by simpa [r] using hz
    obtain ⟨i,rfl⟩ := e
    exact ⟨i,mem_univ _,rfl⟩
  · intro i _
    rw [show r i = S.orderEmbOfFin hs i from rfl,slot_order S hs h]
    rfl

/-- The diagonal term of each flag determinant is strictly largest. -/
def PrefersFlags (n : ℕ) (m : MonomialOrder.{0,0} (Param n)) : Prop :=
  ∀ {l : ℕ} (s : Bool) (r : Fin l ↪o Fin n) (h : l ≤ n) (σ : Equiv.Perm (Fin l)),
    σ ≠ 1 → permPower s r h σ ≺[m] permPower s r h 1

/-- A flag determinant, including the empty determinant. -/
def flagDet (s : Bool) (r : Fin l → Fin n) (h : l ≤ n) :=
  ((generic n s).submatrix r (Fin.castLE h)).det

/-- The diagonal order gives both nonvanishing and the exact leading
exponent of every flag minor in either generic matrix. -/
theorem flag_leading {m : MonomialOrder.{0,0} (Param n)} (hm : PrefersFlags n m)
    (s : Bool) (S : Finset (Fin n)) (hs : S.card = l) (h : l ≤ n) :
    flagDet s (S.orderEmbOfFin hs) h ≠ 0 ∧
    m.degree (flagDet s (S.orderEmbOfFin hs) h) = flag s S := by
  let r := S.orderEmbOfFin hs
  let g (σ : Equiv.Perm (Fin l)) : MvPolynomial (Param n) ℂ :=
    ∏ i, X (.inl (s,r (σ i),i.castLE h))
  let f (σ : Equiv.Perm (Fin l)) := C ((Equiv.Perm.sign σ : ℤ) : ℂ) * g σ
  have eq : flagDet s r h = ∑ σ, f σ := by
    rw [flagDet,det_apply']
    simp only [f,g,generic,submatrix_apply,of_apply,map_intCast]
  have fg : f 1 = g 1 := by simp [f]
  have dg (σ : Equiv.Perm (Fin l)) : m.degree (g σ) = permPower s r h σ := by
    rw [show g σ = _ from rfl]
    simp only [g,m.degree_prod (fun _ _ => X_ne_zero _),MonomialOrder.degree_X,permPower]
  have nz : f 1 ≠ 0 := by
    rw [fg]
    exact prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _
  have lt (σ : Equiv.Perm (Fin l)) (_ : σ ∈ univ) (ne : σ ≠ 1) (_ : f σ ≠ 0) :
      m.degree (f σ) ≺[m] m.degree (f 1) := by
    rw [fg,dg]
    apply lt_of_le_of_lt m.degree_mul_le
    rw [m.degree_C,zero_add,dg]
    exact hm s r h σ ne
  obtain ⟨nonzero,lead⟩ := unique_term m univ f 1 (mem_univ _) nz lt
  change flagDet s r h ≠ 0 ∧ m.degree (flagDet s r h) = _
  rw [eq,lead,fg,dg,permPower_id s S hs h]
  exact ⟨nonzero,rfl⟩

/-- The whole generic determinant has the full diagonal exponent. -/
theorem generic_leading {m : MonomialOrder.{0,0} (Param n)} (hm : PrefersFlags n m)
    (s : Bool) :
    (generic n s).det ≠ 0 ∧ m.degree (generic n s).det = flag s univ := by
  have e : (univ : Finset (Fin n)).card = n := by simp
  have hid : id = ⇑((univ : Finset (Fin n)).orderEmbOfFin e) :=
    orderEmbOfFin_unique e (f := id) (fun i => mem_univ i) strictMono_id
  have f := flag_leading hm s univ e le_rfl
  rw [← hid] at f
  exact f

end SymFun.HookRibbon.Circular.PrefixSignature
