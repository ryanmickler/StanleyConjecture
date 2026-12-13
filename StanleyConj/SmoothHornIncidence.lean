import StanleyConj.SmoothHornDerivation

/-!
# Separation while preserving a failure of isotropy

For §3, Lemma 4 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), enlarge
the affine space by two tangent vectors. The equations constrain the base
point to a fixed coordinate subspace. Both tangent vectors are taken in
the full variety. The differential of a polynomial vector field transports
these tangent vectors and preserves all the incidence equations.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flow

open WGA MvPolynomial
variable {σ : Type} [Fintype σ]

/-- Coordinates for a point and two independent slots for tangent vectors. -/
abbrev Slots (σ : Type) := σ ⊕ (Bool × σ)

/-- An equation pulled back from the base point. -/
def base (f : Poly σ) : Poly (Slots σ) := rename Sum.inl f

/-- The formal differential of `f` in the tangent slot `b`. -/
def diff (b : Bool) (f : Poly σ) : Poly (Slots σ) :=
  ∑ i, base (pderiv i f) * X (.inr (b,i))

/-- The base point follows the field. The two tangent vectors follow its
differential. -/
def lift (H : σ → Poly σ) : Slots σ → Poly (Slots σ)
  | .inl i => base (H i)
  | .inr (b,i) => diff b (H i)

omit [Fintype σ] in
/-- Pullback evaluates at the base point. -/
theorem eval_base (x : Slots σ → ℂ) (f : Poly σ) :
    eval x (base f) = eval (x ∘ Sum.inl) f := eval_rename _ _ _

/-- The formal differential evaluates to the differential at the base
point applied to the chosen tangent vector. -/
theorem eval_diff (x : Slots σ → ℂ) (b : Bool) (f : Poly σ) :
    eval x (diff b f) = derivAt (x ∘ Sum.inl) f (fun i => x (.inr (b,i))) := by
  simp only [diff, map_sum, map_mul, eval_base, eval_X, derivAt_apply]

omit [Fintype σ] in
/-- Pullback respects multiplication. -/
theorem base_mul (f g : Poly σ) : base (f*g) = base f * base g := map_mul _ _ _

/-- Differentiation in a tangent slot is additive. -/
theorem diff_add (b : Bool) (f g : Poly σ) : diff b (f+g) = diff b f + diff b g := by
  simp only [diff, map_add, base, add_mul, Finset.sum_add_distrib]

/-- The differential obeys the product rule over the base pullback. -/
theorem diff_mul (b : Bool) (f g : Poly σ) :
    diff b (f*g) = diff b f * base g + base f * diff b g := by
  simp only [diff, base, pderiv_mul, map_mul, map_add, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The differential of a coordinate is the matching tangent coordinate. -/
theorem diff_X (b : Bool) (i : σ) : diff b (X i) = X (.inr (b,i)) := by
  classical
  simp [diff, base, pderiv_X, Pi.single_apply, apply_ite (rename _)]

/-- The lifted field induces the original derivation on equations of
the base point. -/
theorem along_base (H : σ → Poly σ) (f : Poly σ) :
    along (lift H) (base f) = base (along H f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [base, along_C]
  | add p q ih jh => simp only [base, map_add, along_add] at *; rw [ih,jh]
  | mul_X p i ih =>
    rw [base_mul, along_mul, ih, along_mul]
    simp only [base, rename_X, along_X, lift, map_add, map_mul]

/-- The differential of a transported equation equals the derivative
of its tangent equation along the lifted field. -/
theorem along_diff (H : σ → Poly σ) (b : Bool) (f : Poly σ) :
    along (lift H) (diff b f) = diff b (along H f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [diff, base, along]
  | add p q ih jh => rw [diff_add, along_add, ih, jh, along_add, diff_add]
  | mul_X p i ih =>
    rw [diff_mul, along_add, along_mul, along_mul, along_base, along_base, ih,
      diff_X, along_X, along_mul, along_X, diff_add, diff_mul, diff_mul, diff_X, lift, along_X]
    ring

/-- The incidence equations. The first ideal cuts out the variety whose
tangents are used. The second ideal imposes additional restrictions on
the base point alone. -/
def equations (J K : Ideal (Poly σ)) : Set (Poly (Slots σ)) :=
  {g | (∃ f ∈ J, g = base f) ∨ (∃ f ∈ K, g = base f) ∨
    ∃ b, ∃ f ∈ J, g = diff b f}

/-- If both base ideals are stable, the ideal of incidence equations
is stable under the lifted field even before passing to its radical. -/
theorem stable_lift {J K : Ideal (Poly σ)} {H : σ → Poly σ}
    (hJ : Stable H J) (hK : Stable H K) :
    Stable (lift H) (Ideal.span (equations J K)) := by
  apply stable_span
  rintro _ (⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩ | ⟨b,f,hf,rfl⟩)
  · rw [along_base]
    exact Ideal.subset_span (Or.inl ⟨_,hJ _ hf,rfl⟩)
  · rw [along_base]
    exact Ideal.subset_span (Or.inr (Or.inl ⟨_,hK _ hf,rfl⟩))
  · rw [along_diff]
    exact Ideal.subset_span (Or.inr (Or.inr ⟨b,_,hJ _ hf,rfl⟩))

/-- The complex points of the enlarged scheme consist of a common zero
and two vectors in the tangent space determined by the first ideal. -/
theorem incidence_iff (J K : Ideal (Poly σ)) (x : Slots σ → ℂ) :
    x ∈ zeroLocus ℂ (Ideal.span (equations J K)) ↔
      (x ∘ Sum.inl) ∈ zeroLocus ℂ J ∧ (x ∘ Sum.inl) ∈ zeroLocus ℂ K ∧
      ∀ b, (fun i => x (.inr (b,i))) ∈ tanAt J (x ∘ Sum.inl) := by
  rw [zeroLocus_span]
  simp only [Set.mem_ofPred_eq, mem_zeroLocus_iff, aeval_eq_eval, mem_tanAt]
  constructor
  · intro h
    refine ⟨fun f hf => ?_, fun f hf => ?_, fun b f hf => ?_⟩
    · exact (eval_base x f).symm.trans (h _ (Or.inl ⟨_,hf,rfl⟩))
    · exact (eval_base x f).symm.trans (h _ (Or.inr (Or.inl ⟨_,hf,rfl⟩)))
    · exact (eval_diff x b f).symm.trans (h _ (Or.inr (Or.inr ⟨b,_,hf,rfl⟩)))
  · rintro ⟨hJ,hK,ht⟩ _ (⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩ | ⟨b,f,hf,rfl⟩)
    · rw [eval_base, hJ f hf]
    · rw [eval_base, hK f hf]
    · rw [eval_diff, ht b f hf]

/-- Evaluating any bilinear form on the two tangent vectors is a
polynomial function on the enlarged space. -/
theorem exists_pairing (B : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) →ₗ[ℂ] ℂ) :
    ∃ g : Poly (Slots σ), ∀ x : Slots σ → ℂ, eval x g =
      B (fun i => x (.inr (false,i))) (fun i => x (.inr (true,i))) := by
  let b := Pi.basisFun ℂ σ
  refine ⟨∑ i, ∑ j, X (.inr (false,i)) * (X (.inr (true,j)) * C (B (b i) (b j))), ?_⟩
  intro x
  have he (v w : σ → ℂ) : B v w = ∑ i, ∑ j, v i * (w j * B (b i) (b j)) := by
    conv_lhs =>
      rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, b, Pi.basisFun_repr]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  simp only [map_sum, map_mul, eval_X, eval_C]

/-- A polynomial vanishing at the original point and changing along
the field must be nonzero somewhere on the same constrained locus of
nonisotropic tangents. The argument applies to an arbitrary bilinear form
and requires no smoothness of the base or the tangent incidence scheme. -/
theorem separate {J K : Ideal (Poly σ)} {H : σ → Poly σ} {p v w : σ → ℂ}
    (B : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) →ₗ[ℂ] ℂ)
    (hJ : Stable H J) (hK : Stable H K)
    (hp : p ∈ zeroLocus ℂ J) (hp' : p ∈ zeroLocus ℂ K)
    (hv : v ∈ tanAt J p) (hw : w ∈ tanAt J p) (hb : B v w ≠ 0)
    {f : Poly σ} (hf : eval p f = 0) (hd : eval p (along H f) ≠ 0) :
    ∃ q ∈ zeroLocus ℂ J, q ∈ zeroLocus ℂ K ∧ eval q f ≠ 0 ∧
      ∃ a ∈ tanAt J q, ∃ b ∈ tanAt J q, B a b ≠ 0 := by
  obtain ⟨g,hg⟩ := exists_pairing B
  let x : Slots σ → ℂ := Sum.elim p (fun u => if u.1 then w u.2 else v u.2)
  have hx : x ∈ zeroLocus ℂ (Ideal.span (equations J K)) := by
    apply (incidence_iff _ _ _).mpr
    exact ⟨hp, hp', fun b => by cases b; exact hv; exact hw⟩
  have hn : eval x (along (lift H) (base f * g)) ≠ 0 := by
    rw [along_mul, along_base, map_add, map_mul, map_mul, eval_base, eval_base, hg]
    change eval p (along H f) * B v w + eval p f * _ ≠ 0
    rw [hf, zero_mul, add_zero]
    exact mul_ne_zero hd hb
  obtain ⟨y,hy,hy'⟩ := (stable_lift hJ hK).exists_ne hx hn
  obtain ⟨hq,hq',ht⟩ := (incidence_iff J K y).mp hy
  rw [map_mul, eval_base, hg, mul_ne_zero_iff] at hy'
  exact ⟨_, hq, hq', hy'.1, _, ht false, _, ht true, hy'.2⟩

end UnionCorr.StanleySmooth.Horn.Flow
