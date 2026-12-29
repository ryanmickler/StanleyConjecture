import StanleyConj.DolegaEndpointsReference

/-!
# The diagonal action on the component of an allocation

The scaling and a permutation of the labels act together on each algebra in (3) of
`notes/macdonald_cumulants/schur_positivity.md`. This file computes the part of this action that
maps the component of an allocation to itself. If the permutation fixes the allocation, the action
on polynomials scales the shifts and the coordinates and renames the labels. If the permutation
moves the allocation, the part is zero.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical MvPolynomial Equiv Refinement

variable {I L σ R : Type} [CommRing R] [Algebra (MvPolynomial σ ℂ) R]
  {z : Fin 2 → ℂ} {u : L × Fin 2 → R}
  {c : L → I} {π : Setoid I} {J : Ideals (MvPolynomial σ ℂ) c π}

/-- The permutation k preserves the block of every label under the allocation a. -/
def Fixes (a : Allocation c π) (k : Perm L) := ∀ l, a.val (k l) = a.val l

/-- The permutation that k induces on the labels of one block. -/
def Fixes.perm {a : Allocation c π} {k : Perm L} (h : Fixes a k) (i : Quotient π) :
    Perm {l // a.val l = i} :=
  k.subtypeEquiv fun l => by rw [h l]

/-- The permutation k fixes the allocation of g exactly when gk has the same allocation. -/
theorem fixes_iff (a : Allocation c π) (k g : Perm L) (h : alloc c π g = a) :
    Fixes a k ↔ alloc c π (g * k) = a := by
  subst a
  exact ⟨fun e => Subtype.ext (funext e), fun e l => congrFun (congrArg Subtype.val e) l⟩

namespace Reference
variable (T : Reference z σ u) (H : Presents u J)

/-- The ring map that scales the shifts and the coordinates and renames the labels by k. -/
def transform (z : Fin 2 → ℂ) (σ : Type) (k : Perm L) :
    Plane (MvPolynomial σ ℂ) L →+* Plane (MvPolynomial σ ℂ) L :=
  eval₂Hom (C.comp (aeval (fun i : σ => C (z 0) * X i)).toRingHom)
    fun v => C (C (z v.2)) * X (k v.1, v.2)

/-- The value of the transformed polynomial at g is the scaled value of the polynomial at gk. -/
theorem value_transform (g k : Perm L) (p : Plane (MvPolynomial σ ℂ) L) :
    value _ u g (transform z σ k p) = T.op (value _ u (g * k) p) := by
  induction p using MvPolynomial.induction_on with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    apply congrArg (fun r => T.op (value _ u (g * k) p) * r)
    simp only [transform, eval₂Hom_X', map_mul, value, aeval_C, aeval_X, T.coord]
    rfl
  | C r =>
    simp only [transform, eval₂Hom_C, RingHom.comp_apply, value, aeval_C]
    change algebraMap (MvPolynomial σ ℂ) R ((aeval (fun i : σ => C (z 0) * X i)) r) =
      T.op (algebraMap (MvPolynomial σ ℂ) R r)
    induction r using MvPolynomial.induction_on with
    | C r => rw [aeval_C]; exact (T.fixed r).symm
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, aeval_X, map_mul, map_mul, map_mul, T.shift]
      rfl

/-- A component of an element of the algebra is determined by its values at the permutations with
that allocation. -/
theorem component_eq {a : Allocation c π} (x : Product J) (q : Plane (MvPolynomial σ ℂ) L)
    (he : ∀ g, alloc c π g = a → ev H g x = value _ u g q) :
    x a = Ideal.Quotient.mk _ q := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x a)
  rw [← hp, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, H a]
  intro g hg
  rw [map_sub, sub_eq_zero, ← he g hg]
  exact (H.realize_apply x hp hg).symm

variable [Fintype L]

/-- If k fixes the allocation a, the joint action maps the component of a to itself by the
transformation of polynomials. -/
theorem component_fixed (a : Allocation c π) (k : Perm L) (hk : Fixes a k)
    (p : Plane (MvPolynomial σ ℂ) L) :
    H.action k (T.scale H (Pi.single a (Ideal.Quotient.mk (J a) p))) a =
      Ideal.Quotient.mk _ (transform z σ k p) := by
  apply component_eq H
  intro g hg
  rw [ev_perm, T.ev_scale, T.value_transform]
  exact congrArg T.op (H.realize_apply _ (by rw [Pi.single_eq_same]) ((fixes_iff a k g hg).mp hk))

/-- If k moves the allocation a, the joint action maps the component of a to an element whose
component at a is zero. -/
theorem component_moved (a : Allocation c π) (k : Perm L) (hk : ¬ Fixes a k)
    (x : Plane (MvPolynomial σ ℂ) L ⧸ J a) :
    H.action k (T.scale H (Pi.single a x)) a = 0 := by
  rw [← map_zero (Ideal.Quotient.mk (J a))]
  apply component_eq H
  intro g hg
  have hn : alloc c π (g * k) ≠ a := mt (fixes_iff a k g hg).mpr hk
  rw [ev_perm, T.ev_scale, ev_apply, Pi.single_eq_of_ne hn, map_zero, map_zero, map_zero]

end Reference
end
end Dolega.Endpoints
