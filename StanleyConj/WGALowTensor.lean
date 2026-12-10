import StanleyConj.WGALowDefs
import StanleyConj.GenTCMaps

/-!
# Lowest forms: lemmas for Lemma 4.4 (b) of the window germ note

Proves the lemmas for part (b) of Lemma 4.4 (`lem:low`) of `window_germ_algebraic.tex` (version of
8 December 2026, ours, unpublished, called the note below; statement lines 604–606, proof lines
629–648). The statement `LowFormDisjoint` is in `WGALowDefs.lean` and the theorem in
`WGALow.lean`.

The coordinates of `σ` are written `x` and those of `τ` are written `y`. For linear maps
`α : ℂ[x] → ℂ[x]` and `β : ℂ[y] → ℂ[y]`, `tens α β : ℂ[x,y] → ℂ[x,y]` is the linear map
`α ⊗ β` under `ℂ[x,y] = ℂ[x] ⊗ ℂ[y]`. It is defined on the basis of monomials, and no tensor
product of modules is used.

* `tens_mul`: `tens α β (p q) = α(p) β(q)` for `p ∈ ℂ[x]`, `q ∈ ℂ[y]`.
* `tens_eq_zero_of_mem`: if `α` vanishes on `I₁` and `β` on `I₂`, then `tens α β` vanishes on
  `I₁ ℂ[x,y] + I₂ ℂ[x,y]`.
* `exists_extend`: a linear map `Φ` that vanishes on `I` and is `θ ∘ (part of degree i)` on the
  polynomials with no term of degree less than `i`, when `θ` vanishes on `in(I)`.
* `exists_proj`: a linear map `π` that vanishes on an ideal `T` with `p - π(p) ∈ T` for all `p`.
* `sub_tens_mem`: `F - tens π₁ π₂ F ∈ T₁ ℂ[x,y] + T₂ ℂ[x,y]` for such `π₁`, `π₂`.
* `tens_homogeneousComponent`: `tens α β` of the part of degree `d` is the sum over `i + j = d`
  of the `tens (α ∘ (part of degree i)) (β ∘ (part of degree j))`.
* `homogeneousComponent_mem_of_mem`: the inclusion `⊆` of Lemma 4.4 (b), degree by degree.
* `rename_lowForm_mem`: for the inclusion `⊇`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open StairTC StairTC.FreeAux

noncomputable section

namespace Low

section Rename

variable {α β : Type*}

/-- The monomial `x^a` has no term of degree less than `i` when `i ≤ |a|`. -/
theorem monomial_mem_degGe {i : ℕ} {a : α →₀ ℕ} (h : i ≤ a.degree) :
    (monomial a (1 : ℂ)) ∈ (degGe i : Ideal (MvPolynomial α ℂ)) :=
  mem_degGe_of_le h (mem_degGe_of_isHomogeneous (isHomogeneous_monomial 1 rfl))

/-- The part of degree `i` of the monomial `x^a`. -/
theorem homogeneousComponent_monomial (i : ℕ) (a : α →₀ ℕ) (c : ℂ) :
    homogeneousComponent i (monomial a c) = if i = a.degree then monomial a c else 0 :=
  homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)

/-- Renaming the variables commutes with the part of degree `k`. -/
theorem homogeneousComponent_rename (f : α → β) (k : ℕ) (p : MvPolynomial α ℂ) :
    homogeneousComponent k (rename f p) = rename f (homogeneousComponent k p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have hdeg : (u.mapDomain f).degree = u.degree := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.degree_eq_weight_one, weight_mapDomain]
    rw [rename_monomial, homogeneousComponent_monomial, homogeneousComponent_monomial, hdeg]
    split_ifs
    · rw [rename_monomial]
    · rw [map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

/-- Renaming the variables maps `degGe k` into `degGe k`. -/
theorem rename_mem_degGe (f : α → β) {k : ℕ} {p : MvPolynomial α ℂ}
    (hp : p ∈ (degGe k : Ideal (MvPolynomial α ℂ))) :
    rename f p ∈ (degGe k : Ideal (MvPolynomial β ℂ)) :=
  algHom_mem_degGe (rename f) (fun v => by simp) hp

/-- If the image of `a` under a renaming of the variables lies in `J`, the image of the lowest
form of `a` lies in the tangent cone ideal of `J`. -/
theorem rename_lowForm_mem (J : Ideal (MvPolynomial β ℂ)) (f : α → β) (a : MvPolynomial α ℂ)
    (h : rename f a ∈ J) : rename f (lowForm a) ∈ tangentConeIdeal J := by
  rw [lowForm, ← homogeneousComponent_rename]
  exact homogeneousComponent_mem_tangentConeIdeal J h (rename_mem_degGe f (mem_degGe_lowDeg a))

end Rename

section Tensor

variable {σ τ : Type*}

/-- The monomial `x^a y^b` is the product of `x^a` and `y^b`. -/
theorem rename_monomial_mul (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    rename Sum.inl (monomial a (1 : ℂ)) * rename Sum.inr (monomial b (1 : ℂ)) =
      (monomial (Finsupp.sumElim a b) 1 : MvPolynomial (σ ⊕ τ) ℂ) := by
  rw [rename_monomial, rename_monomial, monomial_mul, one_mul, sumElim_eq_add]

/-- A monomial of `ℂ[x,y]` with a coefficient is a multiple of a product `x^a y^b`. -/
theorem monomial_eq_smul (m : σ ⊕ τ →₀ ℕ) (c : ℂ) :
    (monomial m c : MvPolynomial (σ ⊕ τ) ℂ) =
      c • (rename Sum.inl (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).1 (1 : ℂ)) *
        rename Sum.inr (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 (1 : ℂ))) := by
  rw [rename_monomial_mul, sumElim_fst_snd, smul_monomial, smul_eq_mul, mul_one]

/-- The linear map `α ⊗ β` on `ℂ[x,y] = ℂ[x] ⊗ ℂ[y]`: it maps the monomial `x^a y^b` to
`α(x^a) β(y^b)`. -/
def tens (α : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ)
    (β : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial τ ℂ) :
    MvPolynomial (σ ⊕ τ) ℂ →ₗ[ℂ] MvPolynomial (σ ⊕ τ) ℂ :=
  (basisMonomials (σ ⊕ τ) ℂ).constr ℂ fun m =>
    rename Sum.inl (α (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).1 1)) *
      rename Sum.inr (β (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 1))

variable (α α' : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ)
  (β β' : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)

theorem tens_monomial (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    tens α β (monomial (Finsupp.sumElim a b) 1) =
      rename Sum.inl (α (monomial a 1)) * rename Sum.inr (β (monomial b 1)) := by
  have hp : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumElim a b) = (a, b) :=
    Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (a, b)
  have hm : (monomial (Finsupp.sumElim a b) 1 : MvPolynomial (σ ⊕ τ) ℂ) =
      basisMonomials (σ ⊕ τ) ℂ (Finsupp.sumElim a b) := by
    rw [coe_basisMonomials]
  rw [hm, tens, Module.Basis.constr_basis, hp]

/-- Two linear maps on `ℂ[x,y]` that agree on the monomials `x^a y^b` are equal. -/
theorem lin_ext {f g : MvPolynomial (σ ⊕ τ) ℂ →ₗ[ℂ] MvPolynomial (σ ⊕ τ) ℂ}
    (h : ∀ (a : σ →₀ ℕ) (b : τ →₀ ℕ),
      f (monomial (Finsupp.sumElim a b) 1) = g (monomial (Finsupp.sumElim a b) 1)) : f = g := by
  apply (basisMonomials (σ ⊕ τ) ℂ).ext
  intro m
  have h1 := h (Finsupp.sumFinsuppEquivProdFinsupp m).1 (Finsupp.sumFinsuppEquivProdFinsupp m).2
  rw [sumElim_fst_snd] at h1
  rw [coe_basisMonomials]
  exact h1

/-- `tens α β (p q) = α(p) β(q)` for `p ∈ ℂ[x]` and `q ∈ ℂ[y]`. -/
theorem tens_mul (p : MvPolynomial σ ℂ) (q : MvPolynomial τ ℂ) :
    tens α β (rename Sum.inl p * rename Sum.inr q) =
      rename Sum.inl (α p) * rename Sum.inr (β q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    induction q using MvPolynomial.induction_on' with
    | monomial b c' =>
      have e1 : (monomial a c : MvPolynomial σ ℂ) = c • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have e2 : (monomial b c' : MvPolynomial τ ℂ) = c' • monomial b 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [e1, e2]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, rename_monomial_mul, tens_monomial]
    | add q q' hq hq' => rw [map_add, mul_add, map_add, hq, hq', map_add, map_add, mul_add]
  | add p p' hp hp' => rw [map_add, add_mul, map_add, hp, hp', map_add, map_add, add_mul]

/-- If `α` vanishes on the ideal `I₁` of `ℂ[x]`, then `tens α β` vanishes on the multiples of the
elements of `I₁`. -/
theorem tens_mul_rename_inl (I₁ : Ideal (MvPolynomial σ ℂ)) (hα : ∀ p ∈ I₁, α p = 0)
    (F : MvPolynomial (σ ⊕ τ) ℂ) (p : MvPolynomial σ ℂ) (hp : p ∈ I₁) :
    tens α β (F * rename Sum.inl p) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : ∀ (A : MvPolynomial σ ℂ) (B : MvPolynomial τ ℂ),
        (rename Sum.inl A * rename Sum.inr B : MvPolynomial (σ ⊕ τ) ℂ) * rename Sum.inl p =
          rename Sum.inl (A * p) * rename Sum.inr B := by
      intro A B
      rw [map_mul]; ring
    rw [monomial_eq_smul, smul_mul_assoc, map_smul, e, tens_mul, hα _ (I₁.mul_mem_left _ hp),
      map_zero, zero_mul, smul_zero]
  | add F G hF hG => rw [add_mul, map_add, hF, hG, add_zero]

/-- If `β` vanishes on the ideal `I₂` of `ℂ[y]`, then `tens α β` vanishes on the multiples of the
elements of `I₂`. -/
theorem tens_mul_rename_inr (I₂ : Ideal (MvPolynomial τ ℂ)) (hβ : ∀ q ∈ I₂, β q = 0)
    (F : MvPolynomial (σ ⊕ τ) ℂ) (q : MvPolynomial τ ℂ) (hq : q ∈ I₂) :
    tens α β (F * rename Sum.inr q) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : ∀ (A : MvPolynomial σ ℂ) (B : MvPolynomial τ ℂ),
        (rename Sum.inl A * rename Sum.inr B : MvPolynomial (σ ⊕ τ) ℂ) * rename Sum.inr q =
          rename Sum.inl A * rename Sum.inr (B * q) := by
      intro A B
      rw [map_mul]; ring
    rw [monomial_eq_smul, smul_mul_assoc, map_smul, e, tens_mul, hβ _ (I₂.mul_mem_left _ hq),
      map_zero, mul_zero, smul_zero]
  | add F G hF hG => rw [add_mul, map_add, hF, hG, add_zero]

/-- If `α` vanishes on `I₁` and `β` vanishes on `I₂`, then `tens α β` vanishes on
`I₁ ℂ[x,y] + I₂ ℂ[x,y]`. -/
theorem tens_eq_zero_of_mem (I₁ : Ideal (MvPolynomial σ ℂ)) (I₂ : Ideal (MvPolynomial τ ℂ))
    (hα : ∀ p ∈ I₁, α p = 0) (hβ : ∀ q ∈ I₂, β q = 0) {g : MvPolynomial (σ ⊕ τ) ℂ}
    (hg : g ∈ I₁.map (rename (Sum.inl : σ → σ ⊕ τ)) ⊔ I₂.map (rename (Sum.inr : τ → σ ⊕ τ))) :
    tens α β g = 0 := by
  obtain ⟨g1, h1, g2, h2, rfl⟩ := Submodule.mem_sup.1 hg
  clear hg
  have k1 : ∀ F : MvPolynomial (σ ⊕ τ) ℂ, tens α β (F * g1) = 0 := by
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro F
      exact tens_mul_rename_inl α β I₁ hα F p hp
    | zero => intro F; rw [mul_zero, map_zero]
    | add x y _ _ hx hy => intro F; rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => intro F; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have k2 : ∀ F : MvPolynomial (σ ⊕ τ) ℂ, tens α β (F * g2) = 0 := by
    induction h2 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro F
      exact tens_mul_rename_inr α β I₂ hβ F q hq
    | zero => intro F; rw [mul_zero, map_zero]
    | add x y _ _ hx hy => intro F; rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => intro F; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have h3 := k1 1
  have h4 := k2 1
  rw [one_mul] at h3 h4
  rw [map_add, h3, h4, add_zero]

/-- Two maps `tens α β` and `tens α' β'` agree on a polynomial with no term of degree less than
`d` if `α(x^a) β(y^b) = α'(x^a) β'(y^b)` for all `a`, `b` with `|a| + |b| ≥ d`. -/
theorem tens_congr_on {d : ℕ} {F : MvPolynomial (σ ⊕ τ) ℂ}
    (hF : F ∈ (degGe d : Ideal (MvPolynomial (σ ⊕ τ) ℂ)))
    (h : ∀ (a : σ →₀ ℕ) (b : τ →₀ ℕ), d ≤ a.degree + b.degree →
      (rename Sum.inl (α (monomial a 1)) * rename Sum.inr (β (monomial b 1)) :
          MvPolynomial (σ ⊕ τ) ℂ) =
        rename Sum.inl (α' (monomial a 1)) * rename Sum.inr (β' (monomial b 1))) :
    tens α β F = tens α' β' F := by
  have hsum : F = ∑ m ∈ F.support, monomial m (coeff m F) := F.as_sum
  rw [hsum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : d ≤ m.degree := hF m hm
  rw [monomial_eq_smul, map_smul, map_smul, tens_mul, tens_mul]
  rw [h _ _ (by rw [← degree_sumElim, sumElim_fst_snd]; exact hdeg)]

/-- `tens α β` of the part of degree `d` of `F` is the sum over `i + j = d` of the maps
`tens (α ∘ (part of degree i)) (β ∘ (part of degree j))` applied to `F`. -/
theorem tens_homogeneousComponent (d : ℕ) (F : MvPolynomial (σ ⊕ τ) ℂ) :
    tens α β (homogeneousComponent d F) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
        tens (α ∘ₗ homogeneousComponent ij.1) (β ∘ₗ homogeneousComponent ij.2) F := by
  have h : (tens α β) ∘ₗ (homogeneousComponent d) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
        tens (α ∘ₗ homogeneousComponent ij.1) (β ∘ₗ homogeneousComponent ij.2) := by
    apply lin_ext
    intro a b
    rw [LinearMap.comp_apply, LinearMap.sum_apply, homogeneousComponent_monomial, degree_sumElim]
    simp only [tens_monomial, LinearMap.comp_apply, homogeneousComponent_monomial]
    by_cases hd : d = a.degree + b.degree
    · rw [if_pos hd, tens_monomial, Finset.sum_eq_single (a.degree, b.degree)]
      · rw [if_pos rfl, if_pos rfl]
      · rintro ⟨i, j⟩ hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        by_cases hi : i = a.degree
        · have hj : j ≠ b.degree := by
            rintro rfl
            exact hne (by rw [hi])
          rw [if_neg hj, map_zero, map_zero, mul_zero]
        · rw [if_neg hi, map_zero, map_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 hd.symm) hnot
    · rw [if_neg hd, map_zero]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : i = a.degree
      · have hj : j ≠ b.degree := by
          rintro rfl
          exact hd (by rw [← hij, hi])
        rw [if_neg hj, map_zero, map_zero, mul_zero]
      · rw [if_neg hi, map_zero, map_zero, zero_mul]
  have h2 := LinearMap.congr_fun h F
  rw [LinearMap.comp_apply, LinearMap.sum_apply] at h2
  exact h2

end Tensor

section Extend

variable {σ : Type*}

/-- Let `θ` be a linear map on `ℂ[x]` that vanishes on the parts of degree `i` of the elements of
`I` with no term of degree less than `i`. Then there is a linear map `Φ` that vanishes on `I` and
maps a polynomial `p` with no term of degree less than `i` to `θ` of the part of degree `i` of
`p`. -/
theorem exists_extend (I : Ideal (MvPolynomial σ ℂ)) (i : ℕ)
    (θ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ)
    (hθ : ∀ a ∈ I, a ∈ (degGe i : Ideal (MvPolynomial σ ℂ)) →
      θ (homogeneousComponent i a) = 0) :
    ∃ Φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ, (∀ a ∈ I, Φ a = 0) ∧
      ∀ p ∈ (degGe i : Ideal (MvPolynomial σ ℂ)), Φ p = θ (homogeneousComponent i p) := by
  let S : Submodule ℂ (MvPolynomial σ ℂ) :=
    (degGe i : Ideal (MvPolynomial σ ℂ)).restrictScalars ℂ
  let N : Submodule ℂ (MvPolynomial σ ℂ) := I.restrictScalars ℂ
  let u : S →ₗ[ℂ] (MvPolynomial σ ℂ ⧸ N) := N.mkQ ∘ₗ S.subtype
  let L : S →ₗ[ℂ] MvPolynomial σ ℂ := θ ∘ₗ (homogeneousComponent i) ∘ₗ S.subtype
  have hker : LinearMap.ker u ≤ LinearMap.ker L := by
    intro s hs
    rw [LinearMap.mem_ker] at hs ⊢
    have hsN : (s : MvPolynomial σ ℂ) ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hs
    exact hθ s hsN s.2
  let L' : LinearMap.range u →ₗ[ℂ] MvPolynomial σ ℂ :=
    ((LinearMap.ker u).liftQ L hker) ∘ₗ u.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend L'
  refine ⟨g ∘ₗ N.mkQ, ?_, ?_⟩
  · intro a ha
    show g (N.mkQ a) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 ha, map_zero]
  · intro p hp
    have h1 : g (N.mkQ p) = L' ⟨u ⟨p, hp⟩, LinearMap.mem_range_self u _⟩ := by
      rw [← hg]
      rfl
    show g (N.mkQ p) = _
    rw [h1]
    show (LinearMap.ker u).liftQ L hker (u.quotKerEquivRange.symm ⟨u ⟨p, hp⟩, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl

/-- For an ideal `T` of `ℂ[x]` there is a linear map `π` on `ℂ[x]` that vanishes on `T` and has
`p - π(p) ∈ T` for every `p`: the projection onto a linear complement of `T`. -/
theorem exists_proj (T : Ideal (MvPolynomial σ ℂ)) :
    ∃ π : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ, (∀ t ∈ T, π t = 0) ∧ ∀ p, p - π p ∈ T := by
  let N : Submodule ℂ (MvPolynomial σ ℂ) := T.restrictScalars ℂ
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ N)
  refine ⟨s ∘ₗ N.mkQ, ?_, ?_⟩
  · intro t ht
    show s (N.mkQ t) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 ht, map_zero]
  · intro p
    have h1 : N.mkQ (s (N.mkQ p)) = N.mkQ p := LinearMap.congr_fun hs (N.mkQ p)
    have h2 : N.mkQ (p - s (N.mkQ p)) = 0 := by
      rw [map_sub, h1, sub_self]
    exact (Submodule.Quotient.mk_eq_zero N).1 h2

end Extend

section Main

variable {σ τ : Type*}

/-- If `p - π₁(p) ∈ T₁` and `q - π₂(q) ∈ T₂` for all `p ∈ ℂ[x]`, `q ∈ ℂ[y]`, then
`F - tens π₁ π₂ F ∈ T₁ ℂ[x,y] + T₂ ℂ[x,y]` for all `F`. -/
theorem sub_tens_mem (T₁ : Ideal (MvPolynomial σ ℂ)) (T₂ : Ideal (MvPolynomial τ ℂ))
    (π₁ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) (π₂ : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h₁ : ∀ p, p - π₁ p ∈ T₁) (h₂ : ∀ q, q - π₂ q ∈ T₂) (F : MvPolynomial (σ ⊕ τ) ℂ) :
    F - tens π₁ π₂ F ∈
      T₁.map (rename (Sum.inl : σ → σ ⊕ τ)) ⊔ T₂.map (rename (Sum.inr : τ → σ ⊕ τ)) := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : ∀ (A : MvPolynomial σ ℂ) (B : MvPolynomial τ ℂ),
        (rename Sum.inl A * rename Sum.inr B : MvPolynomial (σ ⊕ τ) ℂ) -
            rename Sum.inl (π₁ A) * rename Sum.inr (π₂ B) =
          rename Sum.inl (A - π₁ A) * rename Sum.inr B +
            rename Sum.inl (π₁ A) * rename Sum.inr (B - π₂ B) := by
      intro A B
      rw [map_sub, map_sub]; ring
    rw [monomial_eq_smul, map_smul, tens_mul, ← smul_sub, e, MvPolynomial.smul_eq_C_mul]
    refine Ideal.mul_mem_left _ _ (add_mem ?_ ?_)
    · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h₁ _)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h₂ _)))
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hp hq

/-- The inclusion `⊆` of Lemma 4.4 (b) of the window germ note, degree by degree: if `g` lies in
`I₁ ℂ[x,y] + I₂ ℂ[x,y]` and has no term of degree less than `d`, its part of degree `d` lies in
`in(I₁) ℂ[x,y] + in(I₂) ℂ[x,y]`. -/
theorem homogeneousComponent_mem_of_mem (I₁ : Ideal (MvPolynomial σ ℂ))
    (I₂ : Ideal (MvPolynomial τ ℂ)) {g : MvPolynomial (σ ⊕ τ) ℂ}
    (hg : g ∈ I₁.map (rename (Sum.inl : σ → σ ⊕ τ)) ⊔ I₂.map (rename (Sum.inr : τ → σ ⊕ τ)))
    {d : ℕ} (hd : g ∈ (degGe d : Ideal (MvPolynomial (σ ⊕ τ) ℂ))) :
    homogeneousComponent d g ∈
      (tangentConeIdeal I₁).map (rename (Sum.inl : σ → σ ⊕ τ)) ⊔
        (tangentConeIdeal I₂).map (rename (Sum.inr : τ → σ ⊕ τ)) := by
  obtain ⟨π₁, hπ₁0, hπ₁⟩ := exists_proj (tangentConeIdeal I₁)
  obtain ⟨π₂, hπ₂0, hπ₂⟩ := exists_proj (tangentConeIdeal I₂)
  have h0 : tens π₁ π₂ (homogeneousComponent d g) = 0 := by
    rw [tens_homogeneousComponent]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    dsimp only at hij ⊢
    obtain ⟨Φ, hΦ0, hΦ⟩ := exists_extend I₁ i π₁
      (fun a ha hai => hπ₁0 _ (homogeneousComponent_mem_tangentConeIdeal I₁ ha hai))
    obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_extend I₂ j π₂
      (fun a ha haj => hπ₂0 _ (homogeneousComponent_mem_tangentConeIdeal I₂ ha haj))
    have hc : tens (π₁ ∘ₗ homogeneousComponent i) (π₂ ∘ₗ homogeneousComponent j) g =
        tens Φ Ψ g := by
      apply tens_congr_on _ _ _ _ hd
      intro a b hab
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      by_cases ha : i ≤ a.degree
      · have e1 := hΦ _ (monomial_mem_degGe ha)
        by_cases hb : j ≤ b.degree
        · rw [e1, hΨ _ (monomial_mem_degGe hb)]
        · have e3 : homogeneousComponent i (monomial a (1 : ℂ)) = 0 := by
            rw [homogeneousComponent_monomial, if_neg (by omega)]
          rw [e1, e3, map_zero, map_zero, zero_mul, zero_mul]
      · have e2 := hΨ _ (monomial_mem_degGe (i := j) (a := b) (by omega))
        have e3 : homogeneousComponent j (monomial b (1 : ℂ)) = 0 := by
          rw [homogeneousComponent_monomial, if_neg (by omega)]
        rw [e2, e3, map_zero, map_zero, mul_zero, mul_zero]
    rw [hc]
    exact tens_eq_zero_of_mem Φ Ψ I₁ I₂ hΦ0 hΨ0 hg
  have h1 := sub_tens_mem _ _ π₁ π₂ hπ₁ hπ₂ (homogeneousComponent d g)
  rwa [h0, sub_zero] at h1

end Main

end Low

end

end WGA

end UnionCorr
