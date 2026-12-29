import StanleyConj.DolegaEndpointsScaling
import StanleyConj.DolegaRefinement

/-!
# The scaling of the algebras for all set partitions

The reference product is the tensor product of the ordered covers of the single inputs. By
`StanleyConj.DolegaRefinement`, each algebra in (3) of
`notes/macdonald_cumulants/schur_positivity.md` embeds in a product of copies of it, one for each
permutation of the labels. This file shows that a scaling of the reference product determines a
scaling of every one of these algebras. The scalings commute with the permutations of the labels and
with the refinement maps, and their eigenspaces span. The reference product may have nilpotent
elements.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical MvPolynomial Equiv Refinement

variable {I L σ R : Type} [CommRing R] [Algebra (MvPolynomial σ ℂ) R]
  {z : Fin 2 → ℂ} {u : L × Fin 2 → R}
  {c : L → I} {π τ : Setoid I} {J : Ideals (MvPolynomial σ ℂ) c π}
  {K : Ideals (MvPolynomial σ ℂ) c τ}

/-- The complex constants in the reference ring. -/
def constMap (σ R : Type) [CommRing R] [Algebra (MvPolynomial σ ℂ) R] : ℂ →+* R :=
  (algebraMap (MvPolynomial σ ℂ) R).comp C

/-- A ring map of the reference product that fixes the constants and multiplies the shifts and the
coordinates by their weights. -/
structure Reference (z : Fin 2 → ℂ) (σ : Type) {L R : Type} [CommRing R]
    [Algebra (MvPolynomial σ ℂ) R] (u : L × Fin 2 → R) where
  /-- The endomorphism of the reference ring. -/
  op : R →+* R
  /-- Constants are fixed. -/
  fixed : ∀ r, op (constMap σ R r) = constMap σ R r
  /-- Shifts have horizontal weight. -/
  shift : ∀ i, op (algebraMap (MvPolynomial σ ℂ) R (X i)) =
    constMap σ R (z 0) * algebraMap (MvPolynomial σ ℂ) R (X i)
  /-- Ordered x and y coordinates have the two indicated weights. -/
  coord : ∀ v, op (u v) = constMap σ R (z v.2) * u v

namespace Reference
variable (T : Reference z σ u)

/-- The polynomial p has one weight at every permutation of the labelled points. -/
def Pure (p : Plane (MvPolynomial σ ℂ) L) : Prop :=
  ∃ b, ∀ g : Perm L, T.op (value _ u g p) = constMap σ R (weight z b) * value _ u g p

/-- The weight of a product is the product of the weights. -/
theorem pure_mul {p q} (hp : T.Pure p) (hq : T.Pure q) : T.Pure (p * q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a + b, fun g => ?_⟩
  rw [map_mul, map_mul, ha, hb, weight_add, map_mul]
  ac_rfl

/-- Every polynomial in the labelled coordinates is a sum of polynomials of one weight. -/
theorem polynomial_induction (P : Plane (MvPolynomial σ ℂ) L → Prop)
    (base : ∀ p, T.Pure p → P p) (add : ∀ p q, P p → P q → P (p + q)) (p) : P p := by
  have hc (r : ℂ) : T.Pure (C (C r)) := by
    refine ⟨0, fun g => ?_⟩
    rw [value, aeval_C]
    simpa [weight, constMap] using T.fixed r
  have hx (i : σ) : T.Pure (C (X i)) := by
    refine ⟨horizontal, fun g => ?_⟩
    rw [value, aeval_C, weight_horizontal, T.shift]
  have hv (v : L × Fin 2) : T.Pure (X v) := by
    refine ⟨Finsupp.single v.2 1, fun g => ?_⟩
    rw [value, aeval_X, weight, Finsupp.prod_single_index (by simp), pow_one, T.coord]
  suffices h : ∀ q, T.Pure q → P (p * q) by simpa using h 1 (by simpa using hc 1)
  induction p using MvPolynomial.induction_on with
  | add p r hp hr =>
    intro q hq
    rw [add_mul]
    exact add _ _ (hp q hq) (hr q hq)
  | mul_X p v hp =>
    intro q hq
    rw [mul_assoc]
    exact hp _ (T.pure_mul (hv v) hq)
  | C r =>
    induction r using MvPolynomial.induction_on with
    | C r => exact fun q hq => base _ (T.pure_mul (hc r) hq)
    | add p r hp hr =>
      intro q hq
      rw [map_add, add_mul]
      exact add _ _ (hp q hq) (hr q hq)
    | mul_X p i hp =>
      intro q hq
      rw [map_mul, mul_assoc]
      exact hp _ (T.pure_mul (hx i) hq)

variable (H : Presents u J)

/-- Complex scalars on an endpoint product come from the shift ring,
as in `Dolega.Slices.objModule`. -/
scoped instance (priority := high) complexModule (J : Ideals (MvPolynomial σ ℂ) c π) :
    Module ℂ (Product J) := Module.restrictScalars ℂ (MvPolynomial σ ℂ) _

/-- Use the same scalar action for notation when the product is unfolded. -/
scoped instance (priority := high) complexSMul (J : Ideals (MvPolynomial σ ℂ) c π) :
    SMul ℂ (Product J) := (complexModule J).toSMul

/-- The value of an element of the algebra at the permutation g of the reference labels. -/
def ev (g : Perm L) : Product J →ₐ[MvPolynomial σ ℂ] R :=
  (H.evaluate g).comp (Pi.evalAlgHom _ _ (alloc c π g))

/-- The value at g depends only on the component for the allocation of g. -/
theorem ev_apply (g : Perm L) (x : Product J) :
    ev H g x = H.evaluate g (x (alloc c π g)) := rfl

/-- An element of the algebra is determined by its values. -/
theorem ext {x y : Product J} (he : ∀ g, ev H g x = ev H g y) : x = y :=
  H.bijective.1 (Subtype.ext (funext he))

/-- The values of a complex multiple are the multiples of the values. -/
theorem ev_smul (g : Perm L) (r : ℂ) (x : Product J) :
    ev H g (r • x) = constMap σ R r * ev H g x := by
  change ev H g ((C r : MvPolynomial σ ℂ) • x) = _
  rw [map_smul, Algebra.smul_def]
  rfl

/-- Permuting the labels permutes the values. -/
theorem ev_perm (g k : Perm L) (x : Product J) :
    ev H g (H.action k x) = ev H (g * k) x :=
  congrArg (fun a => a.val g) (H.realize_action k x)

/-- The refinement maps do not change the values. -/
theorem ev_res (D : Presents u K) (h : τ ≤ π) (g : Perm L) (x : Product J) :
    ev D g (refinement H D h x) = ev H g x :=
  congrArg (fun a => a.val g) (refinement_realize H D h x)

variable [Fintype L]

/-- Every element of the algebra is a sum of elements of one weight. -/
theorem induction (P : Product J → Prop)
    (base : ∀ b x, (∀ g, T.op (ev H g x) = constMap σ R (weight z b) * ev H g x) → P x)
    (add : ∀ x y, P x → P y → P (x + y)) (x : Product J) : P x := by
  have h0 : P 0 := base 0 0 (by simp)
  have each (a : Allocation c π) : P (Pi.single a (x a)) := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x a)
    rw [← hp]
    refine T.polynomial_induction (fun p => P (Pi.single a (Ideal.Quotient.mk (J a) p)))
      ?_ ?_ p
    · rintro p ⟨b, hb⟩
      apply base b
      intro g
      by_cases e : alloc c π g = a
      · subst a
        rw [ev_apply, Pi.single_eq_same]
        exact hb g
      · rw [ev_apply, Pi.single_eq_of_ne e, map_zero, map_zero, mul_zero]
    · intro p q hp hq
      rw [map_add, Pi.single_add]
      exact add _ _ hp hq
  let _ : Fintype (Allocation c π) := Fintype.ofFinite _
  rw [← Finset.univ_sum_single x]
  exact Finset.sum_induction _ _ add h0 (fun a _ => each a)

/-- The scaled values of an element are the values of an element of the algebra. -/
theorem exists_scale (x : Product J) : ∃ y : Product J, ∀ g, ev H g y = T.op (ev H g x) := by
  refine T.induction H (fun x => ∃ y, ∀ g, ev H g y = T.op (ev H g x)) ?_ ?_ x
  · exact fun b y h => ⟨weight z b • y, fun g => (ev_smul H g _ _).trans (h g).symm⟩
  · rintro _ _ ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun g => by rw [map_add, map_add, map_add, hv, hw]⟩

/-- The scaling of the algebra for a set partition, as a complex linear map. -/
def scale : Module.End ℂ (Product J) where
  toFun x := (T.exists_scale H x).choose
  map_add' x y := ext H fun g => by
    rw [(T.exists_scale H _).choose_spec, map_add, map_add, map_add,
      (T.exists_scale H _).choose_spec, (T.exists_scale H _).choose_spec]
  map_smul' r x := ext H fun g => by
    rw [(T.exists_scale H _).choose_spec, ev_smul, ev_smul, map_mul, T.fixed,
      (T.exists_scale H _).choose_spec]
    rfl

/-- The values of the scaled element are the scaled values. -/
theorem ev_scale (g) (x) : ev H g (T.scale H x) = T.op (ev H g x) :=
  (T.exists_scale H x).choose_spec g

/-- The eigenspaces of the scaling for the values of the monomials span the algebra. -/
def scaling (hz : Function.Injective (weight z)) : Scaling z (Product J) where
  op := T.scale H
  separates := hz
  spans := by
    apply top_unique
    intro x _
    refine T.induction H (fun y => y ∈ ⨆ b, (T.scale H).eigenspace (weight z b)) ?_ ?_ x
    · intro b y hy
      apply Submodule.mem_iSup_of_mem b
      rw [Module.End.mem_eigenspace_iff]
      exact ext H fun g => by rw [T.ev_scale, hy, ev_smul]
    · exact fun _ _ => Submodule.add_mem _

/-- The scaling multiplies each shift by the first parameter. -/
theorem scale_X (i : σ) (x : Product J) :
    T.scale H ((X i : MvPolynomial σ ℂ) • x) =
      z 0 • (X i : MvPolynomial σ ℂ) • T.scale H x := by
  apply ext H
  intro g
  rw [T.ev_scale, ev_smul, map_smul (ev H g), map_smul (ev H g), T.ev_scale, Algebra.smul_def,
    Algebra.smul_def, map_mul, T.shift, mul_assoc]

/-- The scaling commutes with the permutations of the labels. -/
theorem scale_perm (g : Perm L) (x : Product J) :
    T.scale H (H.action g x) = H.action g (T.scale H x) := by
  apply ext H
  intro k
  rw [T.ev_scale, ev_perm, ev_perm, T.ev_scale]

/-- The scaling commutes with the refinement maps. -/
theorem scale_res (D : Presents u K) (h : τ ≤ π) (x : Product J) :
    T.scale D (refinement H D h x) = refinement H D h (T.scale H x) := by
  apply ext D
  intro g
  rw [T.ev_scale, ev_res, ev_res, T.ev_scale]

omit [Fintype L] in
/-- The permutations of the labels act on the algebra by complex linear maps. -/
def permAction : Perm L →* Module.End ℂ (Product J) where
  toFun g := {
    toFun := H.action g
    map_add' := map_add _
    map_smul' r x := map_smul (H.action g) (C r : MvPolynomial σ ℂ) x }
  map_one' := by
    apply LinearMap.ext
    intro x
    change H.action 1 x = x
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    change H.action (g * k) x = H.action g (H.action k x)
    rw [map_mul]
    rfl

end Reference
end
end Dolega.Endpoints
