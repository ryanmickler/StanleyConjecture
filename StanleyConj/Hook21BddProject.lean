import StanleyConj.Hook21BddTotal

/-!
# Projecting a rational lattice sum

This proves the change of index used in the equal-degree comparison in
our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3. Collecting the terms
over the fibers of an affine map preserves the rational sum when the
support has finite intersection with each fiber. The proof commutes a
single binomial difference through the projection and uses induction.
-/

noncomputable section

open Function Classical

namespace UnionCorr.Zeta.HookFan

variable {G H K : Type*} [Field K]

/-- The terms of an array lying above one index of the projection. -/
def fiberArray (p : G → H) (f : G → K) (y : H) (x : G) : K :=
  if p x = y then f x else 0

/-- The support of the array meets each fiber of `p` in a finite set. -/
def FiniteFibers (p : G → H) (f : G → K) : Prop :=
  ∀ y, HasFiniteSupport (fiberArray p f y)

/-- Collect the finitely many contributing terms above each value. The
sum rule requires the separate hypothesis `FiniteFibers p f`. -/
def project (p : G → H) (f : G → K) (y : H) : K := ∑ᶠ x, fiberArray p f y x

variable {p : G → H} {f : G → K} {a : K}

/-- Every fiber restriction of a finitely supported array is finite. -/
theorem finiteFibers_of_finite (p : G → H) (hf : HasFiniteSupport f) : FiniteFibers p f := by
  intro y
  refine hf.subset ?_
  intro x hx
  simp [mem_support, fiberArray] at hx
  exact hx.2

/-- For a finite array, a projection is a sum of point masses on the
image of the support. -/
private theorem project_finite_eq (p : G → H) (hf : HasFiniteSupport f) (y : H) :
    project p f y = ∑ x ∈ hf.toFinset, if p x = y then f x else 0 := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  simp [mem_support, fiberArray] at hx
  exact hf.mem_toFinset.mpr hx.2

variable [AddCommGroup H]

/-- Projecting a finitely supported array preserves its ordinary total. -/
private theorem finite_project (p : G → H) (hf : HasFiniteSupport f) :
    HasTotal (project p f) (∑ᶠ x, f x) := by
  have h (x : G) : HasTotal (fun y => if p x = y then f x else 0) (f x) := by
    apply HasTotal.single (p x)
    · intro y hy
      exact if_neg (Ne.symm hy)
    · exact if_pos rfl
  simp_rw [show project p f = fun y => ∑ x ∈ hf.toFinset, if p x = y then f x else 0
    from funext (project_finite_eq p hf)]
  rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (fun _ hx => hf.mem_toFinset.mpr hx)]
  exact HasTotal.sum _ (fun i _ => h i)

variable [AddCommGroup G] {L : G → H}

/-- A difference across fibers is the difference of a fiber restriction
and the translated restriction above the shifted index. -/
private theorem fiber_difference (hp : ∀ x v, p (x - v) = p x - L v)
    (f : G → K) (v : G) (c : K) (y : H) :
    fiberArray p (difference v c f) y = fun x =>
      fiberArray p f y x - c * fiberArray p f (y - L v) (x - v) := by
  funext x
  simp only [fiberArray, difference, hp, sub_left_inj]
  split <;> simp

/-- The finite-fiber hypothesis is stable under any binomial difference. -/
theorem FiniteFibers.diff (hf : FiniteFibers p f) (hp : ∀ x v, p (x - v) = p x - L v)
    (v : G) (c : K) : FiniteFibers p (difference v c f) := by
  intro y
  rw [fiber_difference hp]
  exact (hf y).sub (HasFiniteSupport.mul_right (fun _ => c)
    ((hf (y - L v)).preimage (Equiv.subRight v).injective.injOn))

/-- Projection sends a binomial shift to its image under the linear
part of the projection. -/
theorem project_difference (hf : FiniteFibers p f) (hp : ∀ x v, p (x - v) = p x - L v)
    (v : G) (c : K) : project p (difference v c f) = difference (L v) c (project p f) := by
  funext y
  have ht : HasFiniteSupport (fun x => c * fiberArray p f (y - L v) (x - v)) :=
    HasFiniteSupport.mul_right (fun _ => c) ((hf (y - L v)).preimage
      (Equiv.subRight v).injective.injOn)
  have hs : (∑ᶠ x, fiberArray p f (y - L v) (x - v)) = project p f (y - L v) :=
    finsum_comp_equiv (Equiv.subRight v)
  rw [project, fiber_difference hp, finsum_sub_distrib (hf y) ht, ← mul_finsum, hs]
  rfl

/-- An affine projection with finite contributing fibers preserves the
rational total. This applies even when the array itself has infinite
support in both directions. -/
theorem HasTotal.project_eq (h : HasTotal f a) (hf : FiniteFibers p f)
    (hp : ∀ x v, p (x - v) = p x - L v) : HasTotal (project p f) a := by
  induction h with
  | finite hfin ha => rw [← ha]; exact finite_project p hfin
  | clear v c hc _ ih =>
    apply HasTotal.clear (L v) c hc
    rw [← project_difference hf hp v c]
    exact ih (hf.diff hp v c)

end UnionCorr.Zeta.HookFan
