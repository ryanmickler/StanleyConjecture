import StanleyConj.HookRibbonOffBlockAffine
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-!
# Specialization from a punctured affine family

In *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c`, the affine ring is the reduced closure of a locus with nonzero
parameter. Preservation of that locus by the sign and by polynomial shear
lines suffices to descend the actions to its coordinate ring. No generators
of the vanishing ideal are required.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open MvPolynomial

universe u v

variable {K : Type u} [Field K] {ι : Type v} {κ : Type*} {S : Set (ι → K)}

/-- The line through each point in the direction of a polynomial vector
field stays inside the punctured locus. -/
def PreservesLines (S : Set (ι → K)) (V : ι → MvPolynomial ι K) : Prop :=
  ∀ x ∈ S, ∀ s : K, (fun i => x i + s * aeval x (V i)) ∈ S

/-- Differentiate a polynomial along a line at the origin of the line
parameter. The velocity is evaluated at the fixed base point. -/
theorem line_derivative (x : ι → K) (V : ι → MvPolynomial ι K) (f : MvPolynomial ι K) :
    let p := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (aeval x (V i))
    Polynomial.eval 0 (Polynomial.derivative (aeval p f)) =
      aeval x (mkDerivation K V f) := by
  intro p
  have he : (Polynomial.aeval (0 : K)).comp (aeval p) = aeval x := by
    ext i
    simp [p]
  have h0 (g : MvPolynomial ι K) : Polynomial.eval 0 (aeval p g) = aeval x g := by
    simpa using DFunLike.congr_fun he g
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : mkDerivation K V (C c) = 0 := Derivation.map_algebraMap _ _
    simp [hc]
  | add f g hf hg =>
    rw [map_add, map_add, Polynomial.eval_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hf, h0, Derivation.leibniz, mkDerivation_X,
      smul_eq_mul, smul_eq_mul, map_add (aeval x), map_mul (aeval x), map_mul (aeval x), aeval_X]
    simp [p]
    ring

/-- If all the lines stay in the locus over an infinite field, the
corresponding derivation preserves its entire vanishing ideal. -/
theorem derivation_mem_of_lines [Infinite K] {V : ι → MvPolynomial ι K}
    (hV : PreservesLines S V) {f : MvPolynomial ι K} (hf : f ∈ vanishingIdeal K S) :
    mkDerivation K V f ∈ vanishingIdeal K S := by
  intro x hx
  let p := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (aeval x (V i))
  have hzero : aeval p f = 0 := by
    apply Polynomial.funext
    intro s
    have he : (Polynomial.aeval s).comp (aeval p) =
        aeval (fun i => x i + s * aeval x (V i)) := by
      ext i
      simp [p]
      ring
    have hh := DFunLike.congr_fun he f
    rw [show aeval (fun i => x i + s * aeval x (V i)) f = 0 from hf _ (hV x hx s)] at hh
    simpa using hh
  rw [← line_derivative x V f]
  change Polynomial.eval 0 (Polynomial.derivative (aeval p f)) = 0
  rw [hzero, map_zero, Polynomial.eval_zero]

/-- Change signs of precisely the selected coordinates. -/
def changeSign (b : ι → Bool) (x : ι → K) : ι → K :=
  fun i => if b i then -x i else x i

/-- The sign on the punctured locus induces an endomorphism of the affine
closure. On the quotient it still acts diagonally on the coordinates. -/
theorem exists_quotient_sign (b : ι → Bool) (hs : ∀ x ∈ S, changeSign b x ∈ S) :
    let I := vanishingIdeal K S
    let q := Ideal.Quotient.mkₐ K I
    ∃ σ : (MvPolynomial ι K ⧸ I) →ₐ[K] (MvPolynomial ι K ⧸ I),
      ∀ i, σ (q (X i)) = if b i then -q (X i) else q (X i) := by
  let I := vanishingIdeal K S
  let q := Ideal.Quotient.mkₐ K I
  let a : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    aeval (fun i => if b i then -X i else X i)
  have ha (f : MvPolynomial ι K) (hf : f ∈ I) : (q.comp a) f = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    have he : (aeval x).comp a = aeval (changeSign b x) := by
      ext i
      cases h : b i <;> simp [a, changeSign, h]
    exact (DFunLike.congr_fun he f).trans (hf _ (hs x hx))
  refine ⟨Ideal.Quotient.liftₐ I (q.comp a) ha, fun i => ?_⟩
  change ((Ideal.Quotient.liftₐ I (q.comp a) ha).comp q) (X i) = _
  rw [Ideal.Quotient.liftₐ_comp]
  cases h : b i <;> simp [a, h, q, I]

/-- On the reduced closure of a locus where the parameter is nonzero,
multiplication by every power of the parameter is injective. -/
theorem regular_on_closure (u : ι) (hu : ∀ x ∈ S, x u ≠ 0) :
    let I := vanishingIdeal K S
    let q := Ideal.Quotient.mkₐ K I
    ∀ (n : ℕ) (r : MvPolynomial ι K ⧸ I), r * q (X u) ^ n = 0 → r = 0 := by
  intro I q n r
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I r
  intro h
  change q f * q (X u) ^ n = 0 at h
  rw [← map_pow, ← map_mul] at h
  have hm : f * X u ^ n ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  have hz := hm x hx
  rw [map_mul, map_pow, aeval_X] at hz
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (hu x hx))

/-- The coordinate sign is the identity modulo the ideal of flipped
coordinates, in any affine algebra generated by these coordinates. -/
theorem sign_congruent {R : Type*} [CommRing R] [Algebra K R]
    (q : MvPolynomial ι K →ₐ[K] R) (hq : Function.Surjective q)
    (b : ι → Bool) (σ : R →ₐ[K] R)
    (hσ : ∀ i, σ (q (X i)) = if b i then -q (X i) else q (X i))
    (z : R) : z - σ z ∈ Ideal.span (Set.range fun i : {i // b i} => q (X i.val)) := by
  let L := Ideal.span (Set.range fun i : {i // b i} => q (X i.val))
  let π := Ideal.Quotient.mkₐ K L
  have h : π.comp q = (π.comp σ).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (q (X i)) = π (σ (q (X i)))
    rw [hσ]
    split
    · next hi =>
        have h0 : π (q (X i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_range_self (⟨i, hi⟩ : {i // b i})))
        rw [map_neg, h0, neg_zero]
    · rfl
  obtain ⟨f, rfl⟩ := hq z
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h f)

/-- Specialize the affine closure at a point of its special fibre. The
parameter and all polynomials nonzero at the point stay nonzero, the
selected coordinates vanish, and every equation of the family holds.
Only the selected coordinates need agreement of tangent vectors. -/
theorem exists_field_of_closure_on [CharZero K] [Finite ι] [Fintype κ]
    (u : ι) (hu : ∀ x ∈ S, x u ≠ 0)
    (w : ι → K) (hw : ∀ f ∈ vanishingIdeal K S, aeval w f = 0) (hwu : w u = 0)
    (b : ι → Bool) (hbu : b u = false) (hb : ∀ i, b i → w i = 0)
    (hs : ∀ x ∈ S, changeSign b x ∈ S)
    (V : κ → ι → MvPolynomial ι K) (hV : ∀ i, PreservesLines S (V i))
    (hVu : ∀ i, V i u = 0) (hspan : VectorSpanOn (vanishingIdeal K S) w u b V) :
    ∃ (F : Type (max u v)) (_ : Field F) (_ : Algebra K F) (z : ι → F),
      (∀ f ∈ vanishingIdeal K S, aeval z f = 0) ∧ (∀ i, b i → z i = 0) ∧
      z u ≠ 0 ∧ ∀ f : MvPolynomial ι K, aeval w f ≠ 0 → aeval z f ≠ 0 := by
  let I := vanishingIdeal K S
  let R := MvPolynomial ι K ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K I
  let e := Ideal.Quotient.liftₐ I (aeval w) hw
  have he (f) : e (q f) = aeval w f := DFunLike.congr_fun
    (Ideal.Quotient.liftₐ_comp I (aeval w) hw) f
  let y := fun i : {i // b i} => q (X i.val)
  let L := Ideal.span (Set.range y)
  have hL : L ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change e (q (X i.val)) = 0
    rw [he, aeval_X, hb _ i.property]
  have ht : q (X u) ∈ RingHom.ker e := by rw [RingHom.mem_ker, he, aeval_X, hwu]
  obtain ⟨σ, hσ⟩ := exists_quotient_sign b hs
  have hy (i : {i // b i}) : σ (y i) = -y i := (hσ _).trans (ite_eq_left i.property)
  have hfix : σ (q (X u)) = q (X u) := (hσ _).trans (ite_eq_right (by simp [hbu]))
  have hker (i : κ) (f : MvPolynomial ι K) (hf : q f = 0) :
      q (mkDerivation K (V i) f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (derivation_mem_of_lines (hV i)
      (Ideal.Quotient.eq_zero_iff_mem.mp hf))
  let d : κ → Derivation K R R :=
    fun i => Derivation.liftOfSurjective (d := mkDerivation K (V i)) hq (hker i)
  have hd (i j) : d i (q (X j)) = q (V i j) := by
    rw [show d i (q (X j)) = q (mkDerivation K (V i) (X j)) from
      Derivation.liftOfSurjective_apply hq (hker i) _, mkDerivation_X]
  have hdet := detectsAffine_of_vectorSpanOn I w u hwu b V hspan q
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h) e he d hd rfl hL
  have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨F, _, _, φ, hφ, hφt, hunit⟩ := exists_field_of_affine (y := y) rfl
    hL ht (regular_on_closure u hu) σ (sign_congruent q hq b σ hσ) hy hfix d hdet
    (fun i => by rw [hd, hVu, map_zero])
  refine ⟨F, inferInstance, inferInstance, φ.comp q ∘ X, ?_, ?_, hφt, ?_⟩
  · intro f hf
    rw [← aeval_unique (φ.comp q), AlgHom.comp_apply,
      show q f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · intro i hi
    exact hφ _ (Ideal.subset_span (Set.mem_range_self (⟨i, hi⟩ : {i // b i})))
  · intro f hf
    rw [← aeval_unique (φ.comp q)]
    exact hunit (q f) (by rw [RingHom.mem_ker, he]; exact hf)


/-- Specialize the affine closure at a point of its special fibre. The
parameter and all polynomials nonzero at the point stay nonzero, the
selected coordinates vanish, and every equation of the family holds.
The vertical span and point membership are tested before localization. -/
theorem exists_field_of_closure [CharZero K] [Finite ι] [Fintype κ]
    (u : ι) (hu : ∀ x ∈ S, x u ≠ 0)
    (w : ι → K) (hw : ∀ f ∈ vanishingIdeal K S, aeval w f = 0) (hwu : w u = 0)
    (b : ι → Bool) (hbu : b u = false) (hb : ∀ i, b i → w i = 0)
    (hs : ∀ x ∈ S, changeSign b x ∈ S)
    (V : κ → ι → MvPolynomial ι K) (hV : ∀ i, PreservesLines S (V i))
    (hVu : ∀ i, V i u = 0) (hspan : VectorSpan (vanishingIdeal K S) w u V) :
    ∃ (F : Type (max u v)) (_ : Field F) (_ : Algebra K F) (z : ι → F),
      (∀ f ∈ vanishingIdeal K S, aeval z f = 0) ∧ (∀ i, b i → z i = 0) ∧
      z u ≠ 0 ∧ ∀ f : MvPolynomial ι K, aeval w f ≠ 0 → aeval z f ≠ 0 := by
  apply exists_field_of_closure_on u hu w hw hwu b hbu hb hs V hV hVu
  intro v hv heq
  obtain ⟨c, hc⟩ := hspan v hv heq
  exact ⟨c, fun j _ => hc j⟩

end SymFun.HookRibbon.OffBlock
