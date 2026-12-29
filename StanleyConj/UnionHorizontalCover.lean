import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
# The horizontal incidence as ideals on the double cover

Algebraic part of §2 of `notes/skew_flag_lr/flag_pushforward.md`
(29 December 2026).
Work over a commutative ring R with an element y, in particular a polynomial
ring in two variables over an affine base. In the quadratic extension z² = y,
the invariant ideal J + zI records the two inclusions yI ≤ J ≤ I.
This concerns the ideal functor, without imposing flatness or quotient ranks.
-/

namespace UnionCorr.Horizontal.Cover
variable {R : Type*} [CommRing R] {y : R}

/-- The two ideal conditions for a horizontal correspondence over R. -/
structure Pair (y : R) where
  /-- Old ideal. -/
  old : Ideal R
  /-- New ideal. -/
  new : Ideal R
  /-- The output subscheme contains the input. -/
  nested : new ≤ old
  /-- Vertical multiplication annihilates the added quotient. -/
  lower : ∀ a ∈ old, y * a ∈ new

/-- The even part of an ideal upstairs is J. -/
def even (K : Ideal (QuadraticAlgebra R y 0)) : Ideal R where
  carrier := {r | (⟨r,0⟩ : QuadraticAlgebra R y 0) ∈ K}
  zero_mem' := K.zero_mem
  add_mem' {a b} ha hb := by
    change (⟨a+b,0⟩ : QuadraticAlgebra R y 0) ∈ K
    convert K.add_mem (show (⟨a,0⟩ : QuadraticAlgebra R y 0) ∈ K from ha)
      (show (⟨b,0⟩ : QuadraticAlgebra R y 0) ∈ K from hb) using 1
    ext <;> simp
  smul_mem' r a ha := by
    change (⟨r*a,0⟩ : QuadraticAlgebra R y 0) ∈ K
    simpa using K.mul_mem_left ⟨r,0⟩ (show (⟨a,0⟩ : QuadraticAlgebra R y 0) ∈ K from ha)

/-- The coefficient ideal of the odd part is I. -/
def odd (K : Ideal (QuadraticAlgebra R y 0)) : Ideal R where
  carrier := {r | (⟨0,r⟩ : QuadraticAlgebra R y 0) ∈ K}
  zero_mem' := K.zero_mem
  add_mem' {a b} ha hb := by
    change (⟨0,a+b⟩ : QuadraticAlgebra R y 0) ∈ K
    convert K.add_mem (show (⟨0,a⟩ : QuadraticAlgebra R y 0) ∈ K from ha)
      (show (⟨0,b⟩ : QuadraticAlgebra R y 0) ∈ K from hb) using 1
    ext <;> simp
  smul_mem' r a ha := by
    change (⟨0,r*a⟩ : QuadraticAlgebra R y 0) ∈ K
    simpa using K.mul_mem_left ⟨r,0⟩ (show (⟨0,a⟩ : QuadraticAlgebra R y 0) ∈ K from ha)

/-- Multiplying by z gives both incidence conditions. -/
def descend (K : Ideal (QuadraticAlgebra R y 0)) : Pair y where
  old := odd K
  new := even K
  nested := by
    intro a ha
    change (⟨0,a⟩ : QuadraticAlgebra R y 0) ∈ K
    simpa using K.mul_mem_left ⟨0,1⟩ (show (⟨a,0⟩ : QuadraticAlgebra R y 0) ∈ K from ha)
  lower := by
    intro a ha
    change (⟨y*a,0⟩ : QuadraticAlgebra R y 0) ∈ K
    simpa using K.mul_mem_left ⟨0,1⟩ (show (⟨0,a⟩ : QuadraticAlgebra R y 0) ∈ K from ha)

/-- The ideal J + zI. Closure under products uses both conditions. -/
def lift (p : Pair y) : Ideal (QuadraticAlgebra R y 0) where
  carrier := {w | w.re ∈ p.new ∧ w.im ∈ p.old}
  zero_mem' := ⟨p.new.zero_mem,p.old.zero_mem⟩
  add_mem' ha hb := ⟨p.new.add_mem ha.1 hb.1,p.old.add_mem ha.2 hb.2⟩
  smul_mem' w v hv := by
    change (w*v).re ∈ p.new ∧ (w*v).im ∈ p.old
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    exact ⟨p.new.add_mem (p.new.mul_mem_left _ hv.1)
      (by rw [mul_assoc]; exact p.lower _ (p.old.mul_mem_left _ hv.2)),
      p.old.add_mem (p.old.mul_mem_left _ hv.2) (p.old.mul_mem_left _ (p.nested hv.1))⟩

/-- Stability under z ↦ -z. -/
def Stable (K : Ideal (QuadraticAlgebra R y 0)) : Prop := ∀ w ∈ K, star w ∈ K

/-- When 2 is invertible the horizontal incidence is equivalent to invariant
ideals of the quadratic cover. This also applies over nonreduced bases. -/
def equivalence (y : R) (h : IsUnit (2 : R)) :
    Pair y ≃ {K : Ideal (QuadraticAlgebra R y 0) // Stable K} where
  toFun p := ⟨lift p, fun w hw => by
    change (star w).re ∈ p.new ∧ (star w).im ∈ p.old
    simpa only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero]
      using And.intro hw.1 (p.old.neg_mem hw.2)⟩
  invFun K := descend K.val
  left_inv p := by
    have ho : odd (lift p) = p.old := by
      ext a
      change (0 ∈ p.new ∧ a ∈ p.old) ↔ _
      simp
    have he : even (lift p) = p.new := by
      ext a
      change (a ∈ p.new ∧ 0 ∈ p.old) ↔ _
      simp
    change descend (lift p) = p
    unfold descend
    simp only [ho,he]
  right_inv := by
    rintro ⟨K,hK⟩
    apply Subtype.ext
    ext w
    change ((⟨w.re,0⟩ : QuadraticAlgebra R y 0) ∈ K ∧
      (⟨0,w.im⟩ : QuadraticAlgebra R y 0) ∈ K) ↔ w ∈ K
    constructor
    · rintro ⟨ha,hb⟩
      convert K.add_mem ha hb using 1
      ext <;> simp
    · intro hw
      obtain ⟨r,hr⟩ := h.exists_left_inv
      have he : (⟨w.re,0⟩ : QuadraticAlgebra R y 0) ∈ K := by
        have heq : (⟨r,0⟩ : QuadraticAlgebra R y 0) * (w + star w) = ⟨w.re,0⟩ := by
          ext <;> simp [← two_mul, ← mul_assoc,hr]
        exact heq ▸ K.mul_mem_left _ (K.add_mem hw (hK w hw))
      refine ⟨he, ?_⟩
      have heq : w - (⟨w.re,0⟩ : QuadraticAlgebra R y 0) = ⟨0,w.im⟩ := by ext <;> simp
      exact heq ▸ K.sub_mem hw he

end UnionCorr.Horizontal.Cover

namespace UnionCorr.Horizontal.Cover
variable {R : Type*} [CommRing R] {I K : Ideal R}

/-- On the disjoint locus, removing the old component identifies the whole
interval of intermediate ideals with ideals containing the added ideal K.
It takes L to L + K, with inverse M ↦ I ∩ M. See §3 of the endpoint proof. -/
def removeOld (h : I ⊔ K = ⊤) : Set.Icc (I ⊓ K) I ≃o Set.Icc K ⊤ :=
  (infIccOrderIsoIccSup I K).trans (Set.orderIsoOfEq _ _ (by rw [h]))

/-- Horizontal incidence is preserved and reflected on every step of a flag
under the disjoint splitting, over an arbitrary commutative base. -/
theorem removeOld_step (h : I ⊔ K = ⊤) (y : R) (L M : Set.Icc (I ⊓ K) I) :
    (M ≤ L ∧ ∀ a ∈ L.val, y * a ∈ M.val) ↔
    (removeOld h M ≤ removeOld h L ∧
      ∀ a ∈ (removeOld h L).val, y * a ∈ (removeOld h M).val) := by
  rw [OrderIso.le_iff_le]
  apply and_congr_right
  intro _
  change (∀ a ∈ L.val, y * a ∈ M.val) ↔ ∀ a ∈ L.val ⊔ K, y * a ∈ M.val ⊔ K
  constructor
  · intro hy a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_,hy u hu,_,K.mul_mem_left y hv,rfl⟩
  · intro hy a ha
    have he : I ⊓ (M.val ⊔ K) = M.val :=
      congrArg Subtype.val ((infIccOrderIsoIccSup I K).symm_apply_apply M)
    rw [← he]
    exact ⟨I.mul_mem_left y (L.prop.2 ha), hy a ((show L.val ≤ L.val ⊔ K from le_sup_left) ha)⟩

end UnionCorr.Horizontal.Cover

namespace UnionCorr.Horizontal.Cover
variable {R : Type*} [CommRing R] {y : R}

/-- The quotient upstairs splits into the new quotient in even degree and
the old quotient in odd degree. This module identity also holds over an
affine base after restricting scalars. -/
noncomputable def quotientEquiv (p : Pair y) :
    (QuadraticAlgebra R y 0 ⧸ (lift p).restrictScalars R) ≃ₗ[R]
      (R ⧸ p.new) × (R ⧸ p.old) := by
  let f : QuadraticAlgebra R y 0 →ₗ[R] (R ⧸ p.new) × (R ⧸ p.old) :=
    (p.new.mkQ.comp (QuadraticAlgebra.reₗ y 0)).prod (p.old.mkQ.comp (QuadraticAlgebra.imₗ y 0))
  have hs : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨a,rfl⟩ := p.new.mkQ_surjective u
    obtain ⟨b,rfl⟩ := p.old.mkQ_surjective v
    exact ⟨⟨a,b⟩,rfl⟩
  have he : (lift p).restrictScalars R = LinearMap.ker f := by
    ext w
    rw [LinearMap.mem_ker]
    change (w.re ∈ p.new ∧ w.im ∈ p.old) ↔ (p.new.mkQ w.re, p.old.mkQ w.im) = (0,0)
    simp only [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (Submodule.quotEquivOfEq _ _ he).trans (f.quotKerEquivOfSurjective hs)

end UnionCorr.Horizontal.Cover
