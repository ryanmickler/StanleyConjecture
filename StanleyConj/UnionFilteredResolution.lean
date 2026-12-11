import StanleyConj.UnionFilteredFree

/-!
# Euler comparison for the jets of an equivariant resolution

Apply additivity after taking coordinate differences to each boundary
sequence. Only finitely many degrees occur, so the boundary characters
cancel simultaneously in all sufficiently large jet orders. In a free
resolution the closed-fibre character then factors out of the base jets.
-/

open Filter LinearMap
namespace UnionCorr.FilteredTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] [Algebra ℂ R] {I : Ideal R}
variable {ι : Type*} {x : ι → R} {w : ι → ℂ}
variable {A M : Type*} [AddCommGroup A] [Module R A] [Module ℂ A] [IsScalarTower ℂ R A]
variable [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
variable {S : A →ₗ[ℂ] A} {T : M →ₗ[ℂ] M}

/-- The action on the image of an equivariant differential is the
restriction of the target action. It need only be complex linear. -/
def onRange (f : A →ₗ[R] M) (h : ∀ y, T (f y) = f (S y)) : f.range →ₗ[ℂ] f.range :=
  T.restrict (p := f.range.restrictScalars ℂ) (q := f.range.restrictScalars ℂ) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨S a, (h a).symm⟩)

omit [IsScalarTower ℂ R A] in
/-- Multiplication by a coordinate has the same character on a boundary
space as on the ambient term. -/
theorem scales_onRange (f : A →ₗ[R] M) (h : ∀ y, T (f y) = f (S y)) (hT : Scales x w T) :
    Scales x w (onRange f h) := fun i y => Subtype.ext (hT i y)

/-- The zero module has zero trace on every jet. This is used for the
last incoming image of a bounded resolution. -/
theorem jetTraces_subsingleton [Subsingleton M] (hx : Ideal.span (Set.range x) = I)
    (hT : Scales x w T) (n : ℕ) : jetTraces hx hT n = 0 :=
  pieceTrace_eq_zero_of_eq _ _ (by ext y; rw [Subsingleton.elim y 0]; simp)

variable [Fintype ι] [IsNoetherianRing R]
variable {C : Type*} [AddCommGroup C] [Module R C] [Module ℂ C] [IsScalarTower ℂ R C]
variable {U : C →ₗ[ℂ] C}

omit [IsScalarTower ℂ R A] in
/-- For two consecutive maps exact at the middle term and surjective
onto the last, the high jet differences split into the incoming image
and the quotient. Only the middle term needs a finiteness assumption. -/
theorem difference_jetTraces_image [Module.Finite R M]
    (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    (hx : Ideal.span (Set.range x) = I) (hw : ∀ i, w i ≠ 0)
    (hT : Scales x w T) (hU : Scales x w U)
    (f : A →ₗ[R] M) (g : M →ₗ[R] C)
    (he : f.range = g.ker) (hg : Function.Surjective g)
    (hf : ∀ a, T (f a) = f (S a)) (hcomm : ∀ m, U (g m) = g (T m)) :
    ∀ᶠ n in atTop, difference w Finset.univ (jetTraces hx hT) n =
      difference w Finset.univ (jetTraces hx (scales_onRange f hf hT)) n +
      difference w Finset.univ (jetTraces hx hU) n :=
  difference_jetTraces_short_exact hx hw (scales_onRange f hf hT) hT hU f.range.subtype g
    Subtype.val_injective ((Submodule.range_subtype _).trans he) hg (fun _ => rfl) hcomm
    (finiteJets_of_point ε hI) (finiteJets_of_point ε hI)

variable (P : ℕ → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ i, Module ℂ (P i)] [∀ i, IsScalarTower ℂ R (P i)]
variable [∀ i, Module.Finite R (P i)]
variable (d : ∀ i, P (i+1) →ₗ[R] P i) (q : P 0 →ₗ[R] C)
variable (t : ∀ i, P i →ₗ[ℂ] P i)

/-- For a bounded equivariant resolution over a Noetherian complex
algebra, the character of the resolved module and the alternating sum
of the term characters agree after applying the coordinate differences
to sufficiently high jets. There is no strictness assumption on the
differentials for the point-ideal filtration. -/
theorem difference_jetTraces_resolution (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    (hx : Ideal.span (Set.range x) = I) (hw : ∀ i, w i ≠ 0)
    (ht : ∀ i, Scales x w (t i)) (hU : Scales x w U)
    (hd : ∀ i y, t i (d i y) = d i (t (i+1) y)) (hq : ∀ y, U (q y) = q (t 0 y))
    (he : ∀ i, (d (i+1)).range = (d i).ker)
    (he₀ : (d 0).range = q.ker) (hs : Function.Surjective q)
    (m : ℕ) (hm : d m = 0) :
    ∀ᶠ n in atTop, difference w Finset.univ (jetTraces hx hU) n =
      ∑ i ∈ Finset.range (m+1), (-1 : ℂ)^i * difference w Finset.univ (jetTraces hx (ht i)) n := by
  let D := difference w Finset.univ
  let B := fun i => D (jetTraces hx (scales_onRange (d i) (hd i) (ht i)))
  have aux (k : ℕ) : ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range (k+1), (-1 : ℂ)^i * D (jetTraces hx (ht i)) n =
        D (jetTraces hx hU) n + (-1 : ℂ)^k * B k n := by
    induction k with
    | zero =>
      filter_upwards [difference_jetTraces_image ε hI hx hw (ht 0) hU (d 0) q he₀ hs (hd 0) hq]
        with n hn
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
      exact hn.trans (add_comm _ _)
    | succ k ih =>
      have h := difference_jetTraces_image ε hI hx hw (ht (k+1))
        (scales_onRange (d k) (hd k) (ht k)) (d (k+1)) (d k).rangeRestrict
        (by rw [LinearMap.ker_rangeRestrict, he]) (d k).surjective_rangeRestrict
        (hd (k+1)) (fun y => Subtype.ext (hd k y))
      filter_upwards [ih, h] with n hn h'
      change D (jetTraces hx (ht (k+1))) n = B (k+1) n + B k n at h'
      rw [Finset.sum_range_succ, hn, h', pow_succ]
      ring
  have hr : (d m).range = ⊥ := by rw [hm, LinearMap.range_zero]
  let : Subsingleton (d m).range := Submodule.subsingleton_iff_eq_bot.mpr hr
  have hz (n : ℕ) : B m n = 0 := by
    simp [B, D, difference, jetTraces_subsingleton]
  filter_upwards [aux m] with n hn
  rw [hz, mul_zero, add_zero] at hn
  exact hn.symm

/-- If the jets of each resolution term have character `c i` times
that of the base, the alternating sum of these scalars computes the
jet difference of the resolved module relative to the base. For free
terms `jetTraces_free` gives precisely the closed-fibre trace for `c i`. -/
theorem difference_jetTraces_euler (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    (hx : Ideal.span (Set.range x) = I) (hw : ∀ i, w i ≠ 0)
    (ht : ∀ i, Scales x w (t i)) (hU : Scales x w U)
    (hd : ∀ i y, t i (d i y) = d i (t (i+1) y)) (hq : ∀ y, U (q y) = q (t 0 y))
    (he : ∀ i, (d (i+1)).range = (d i).ker)
    (he₀ : (d 0).range = q.ker) (hs : Function.Surjective q)
    (m : ℕ) (hm : d m = 0) (c : ℕ → ℂ) (base : ℕ → ℂ)
    (hc : ∀ i k, jetTraces hx (ht i) k = c i * base k) :
    ∀ᶠ n in atTop, difference w Finset.univ (jetTraces hx hU) n =
      (∑ i ∈ Finset.range (m+1), (-1 : ℂ)^i * c i) * difference w Finset.univ base n := by
  filter_upwards [difference_jetTraces_resolution P d q t ε hI hx hw ht hU hd hq he he₀ hs m hm]
    with n hn
  rw [hn, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  unfold difference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [hc, mul_left_comm]

end
end UnionCorr.FilteredTrace
