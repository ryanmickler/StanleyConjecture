import StanleyConj.WGALowDefs
import StanleyConj.GenTCMaps

/-!
# Lowest forms: lemmas for Lemma 4.4 (c) of the window germ note

Proves the lemmas for part (c) of Lemma 4.4 (`lem:low`) of `window_germ_algebraic.tex` (version of
8 December 2026, ours, unpublished, called the note below; statement lines 607–611, proof lines
650–653). The statement `LowFormRegular` is in `WGALowDefs.lean` and the theorem in
`WGALow.lean`. Here `T` is any ideal of `ℂ[x]` and the `λ_i` are any polynomials in `x`.

* `mem_map_inl_of_monic_mul_mem`: a polynomial `s_v + λ`, with `λ ∈ ℂ[x]`, is a nonzerodivisor
  modulo the extension `T ℂ[x, s]` of an ideal `T` of `ℂ[x]`.
* `subst lam j`: the substitution `s_i ↦ -λ_i` for `i < j`, the identity on the other variables.
* `mem_sup_iff_subst_mem`: `g` lies in `T ℂ[x,s] + (ℓ_i : i < j)` exactly when its image under
  the substitution lies in `T ℂ[x,s]`.
* `isNonzerodivisorMod_linForm`: `ℓ_j` is a nonzerodivisor modulo `T ℂ[x,s] + (ℓ_i : i < j)`.
* `fwd0 T lam`: the homomorphism `ℂ[x,s] → (ℂ[x]/T)[s_{r+1}, …, s_M]` with `s_i ↦ -λ_i`, `i ≤ r`.
* `bwd T lam`: the homomorphism in the other direction, the identity on `x` and on `s_k`, `k > r`.
* `quotEquiv T lam`: the isomorphism `ℂ[x,s]/(T, ℓ_1, …, ℓ_r) ≅ (ℂ[x]/T)[s_{r+1}, …, s_M]`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open StairTC StairTC.FreeAux

noncomputable section

namespace Low

section Monic

variable {α β : Type*}

/-- For a polynomial `h` in the variables `x` (indexed by `α`) and `s` (indexed by `β`), let
`sl b h ∈ ℂ[x]` be the coefficient of `s^b` in `h`, as a polynomial in `x`. The coefficient of
`s^b s_v` in `s_v h` is the coefficient of `s^b` in `h`. -/
theorem sl_add_single_X_mul (b : β →₀ ℕ) (v : β) (h : MvPolynomial (α ⊕ β) ℂ) :
    sl (b + Finsupp.single v 1) (X (Sum.inr v) * h) = sl b h := by
  classical
  ext a
  rw [coeff_sl, coeff_sl]
  have e : Finsupp.sumElim a (b + Finsupp.single v 1) =
      Finsupp.single (Sum.inr v) 1 + Finsupp.sumElim a b := by
    ext x
    rcases x with x | x
    · simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, add_comm]
  rw [e, coeff_X_mul]

/-- The polynomial `s_v + λ`, with `λ` a polynomial in `x`, is a nonzerodivisor modulo the
extension of an ideal `T` of `ℂ[x]` to `ℂ[x, s]`: it has degree `1` in `s_v` with leading
coefficient `1`. -/
theorem mem_map_inl_of_monic_mul_mem (T : Ideal (MvPolynomial α ℂ)) (v : β)
    (l : MvPolynomial α ℂ) {h : MvPolynomial (α ⊕ β) ℂ}
    (hm : (X (Sum.inr v) + rename Sum.inl l) * h ∈ T.map (rename (Sum.inl : α → α ⊕ β))) :
    h ∈ T.map (rename (Sum.inl : α → α ⊕ β)) := by
  have step : ∀ b : β →₀ ℕ, sl (b + Finsupp.single v 1) h ∈ T → sl b h ∈ T := by
    intro b hb
    have h1 := sl_mem_of_mem T hm (b + Finsupp.single v 1)
    have h2 : (X (Sum.inr v) + rename Sum.inl l) * h =
        X (Sum.inr v) * h + h * rename Sum.inl l := by ring
    rw [h2, sl_add, sl_add_single_X_mul, sl_mul_rename] at h1
    exact (Submodule.add_mem_iff_left _ (T.mul_mem_right l hb)).1 h1
  have iter : ∀ (n : ℕ) (b : β →₀ ℕ), sl (b + Finsupp.single v n) h ∈ T → sl b h ∈ T := by
    intro n
    induction n with
    | zero =>
      intro b hb
      rwa [Finsupp.single_zero, add_zero] at hb
    | succ n ih =>
      intro b hb
      apply ih
      apply step
      rwa [add_assoc, ← Finsupp.single_add]
  apply mem_of_sl_mem
  intro b
  apply iter (h.totalDegree + 1) b
  have h0 : sl (b + Finsupp.single v (h.totalDegree + 1)) h = 0 := by
    ext a
    rw [coeff_sl, coeff_zero]
    apply coeff_eq_zero_of_totalDegree_lt
    have h3 : (Finsupp.sumElim a (b + Finsupp.single v (h.totalDegree + 1))).degree =
        a.degree + (b.degree + (h.totalDegree + 1)) := by
      rw [degree_sumElim, map_add Finsupp.degree, Finsupp.degree_single]
    have h4 : (Finsupp.sumElim a (b + Finsupp.single v (h.totalDegree + 1))).degree =
        ∑ i ∈ (Finsupp.sumElim a (b + Finsupp.single v (h.totalDegree + 1))).support,
          (Finsupp.sumElim a (b + Finsupp.single v (h.totalDegree + 1))) i := rfl
    omega
  rw [h0]
  exact zero_mem _

end Monic

section Subst

variable {ξ ι : Type*} {r : ℕ}

/-- The substitution `s_i ↦ -λ_i` for `i < j`, which is the identity on the variables `x`, on the
`s_i` with `i ≥ j`, and on the `s_k` with `k : ι`. -/
def subst (lam : Fin r → MvPolynomial ξ ℂ) (j : ℕ) :
    MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ →ₐ[ℂ] MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ :=
  aeval (Sum.elim (fun a => X (Sum.inl a))
    (Sum.elim
      (fun i : Fin r =>
        if (i : ℕ) < j then -rename Sum.inl (lam i) else X (Sum.inr (Sum.inl i)))
      (fun k => X (Sum.inr (Sum.inr k)))))

/-- The substitution fixes the polynomials in `x`. -/
theorem subst_rename_inl (lam : Fin r → MvPolynomial ξ ℂ) (j : ℕ) (p : MvPolynomial ξ ℂ) :
    subst (ι := ι) lam j (rename Sum.inl p) = rename Sum.inl p := by
  have h : (subst (ι := ι) lam j).comp (rename Sum.inl) = rename Sum.inl := by
    apply algHom_ext
    intro a
    simp [subst]
  exact AlgHom.congr_fun h p

/-- The substitution maps `ℓ_i` to `0` for `i < j`. -/
theorem subst_linForm_of_lt (lam : Fin r → MvPolynomial ξ ℂ) (j : ℕ) (i : Fin r)
    (h : (i : ℕ) < j) : subst (ι := ι) lam j (linForm lam i) = 0 := by
  rw [linForm, map_add, subst_rename_inl]
  simp [subst, h]

/-- The substitution fixes `ℓ_i` for `i ≥ j`. -/
theorem subst_linForm_of_not_lt (lam : Fin r → MvPolynomial ξ ℂ) (j : ℕ) (i : Fin r)
    (h : ¬ (i : ℕ) < j) : subst (ι := ι) lam j (linForm lam i) = linForm lam i := by
  rw [linForm, map_add, subst_rename_inl]
  simp [subst, h]

/-- Every polynomial is congruent to its image under the substitution modulo the `ℓ_i`, `i < j`. -/
theorem sub_subst_mem (lam : Fin r → MvPolynomial ξ ℂ) (j : ℕ)
    (g : MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) :
    g - subst lam j g ∈ Ideal.span
      ((linForm lam : Fin r → MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) '' {i | (i : ℕ) < j}) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have e : subst (ι := ι) lam j (C c) = C c := (subst lam j).commutes c
    rw [e, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    have e : p + q - subst lam j (p + q) = (p - subst lam j p) + (q - subst lam j q) := by
      rw [map_add]; ring
    rw [e]
    exact add_mem hp hq
  | mul_X p v hp =>
    have e : p * X v - subst lam j (p * X v) =
        (p - subst lam j p) * X v + subst lam j p * (X v - subst lam j (X v)) := by
      rw [map_mul]; ring
    rw [e]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with a | i | k
    · simp [subst]
    · by_cases h : (i : ℕ) < j
      · have e2 : X (Sum.inr (Sum.inl i)) - subst (ι := ι) lam j (X (Sum.inr (Sum.inl i))) =
            linForm lam i := by
          simp [subst, h, linForm]
        rw [e2]
        exact Ideal.subset_span ⟨i, h, rfl⟩
      · simp [subst, h]
    · simp [subst]

/-- A polynomial lies in `T ℂ[x,s] + (ℓ_i : i < j)` exactly when its image under the substitution
`s_i ↦ -λ_i`, `i < j`, lies in `T ℂ[x,s]`. -/
theorem mem_sup_iff_subst_mem (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ)
    (j : ℕ) (g : MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) :
    g ∈ T.map (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι))) ⊔ Ideal.span
        ((linForm lam : Fin r → MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) '' {i | (i : ℕ) < j}) ↔
      subst lam j g ∈ T.map (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι))) := by
  constructor
  · intro hg
    have hle : T.map (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι))) ⊔ Ideal.span
        ((linForm lam : Fin r → MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) '' {i | (i : ℕ) < j}) ≤
        (T.map (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι)))).comap (subst lam j) := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro t ht
        rw [Ideal.mem_comap, Ideal.mem_comap, subst_rename_inl]
        exact Ideal.mem_map_of_mem _ ht
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap, subst_linForm_of_lt lam j i hi]
        exact zero_mem _
    exact hle hg
  · intro hg
    have e : g = subst lam j g + (g - subst lam j g) := by ring
    rw [e]
    exact add_mem (Ideal.mem_sup_left hg) (Ideal.mem_sup_right (sub_subst_mem lam j g))

/-- `ℓ_j` is a nonzerodivisor modulo `T ℂ[x,s] + (ℓ_i : i < j)`. -/
theorem isNonzerodivisorMod_linForm (T : Ideal (MvPolynomial ξ ℂ))
    (lam : Fin r → MvPolynomial ξ ℂ) (j : Fin r) :
    IsNonzerodivisorMod
      (T.map (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι))) ⊔
        Ideal.span ((linForm lam : Fin r → MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) '' {i | i < j}))
      (linForm lam j) := by
  intro g hg
  have hset : {i : Fin r | i < j} = {i : Fin r | (i : ℕ) < (j : ℕ)} := rfl
  rw [hset] at hg ⊢
  rw [mem_sup_iff_subst_mem] at hg ⊢
  rw [map_mul, subst_linForm_of_not_lt lam j j (lt_irrefl _)] at hg
  exact mem_map_inl_of_monic_mul_mem T _ _ hg

end Subst

section Quot

variable {ξ ι : Type*} {r : ℕ}

/-- The ideal `(T, ℓ_1, …, ℓ_r)` of `ℂ[x, s]`. -/
abbrev regIdeal (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) :
    Ideal (MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) :=
  T.map (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι))) ⊔
    Ideal.span (Set.range (linForm lam : Fin r → MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ))

/-- The map `ℂ[x, s] → (ℂ[x]/T)[s_{r+1}, …, s_M]` with `x_a ↦ x_a`, `s_i ↦ -λ_i` for `i ≤ r`, and
`s_k ↦ s_k` for `k > r`. -/
def fwd0 (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) :
    MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ →ₐ[ℂ] MvPolynomial ι (MvPolynomial ξ ℂ ⧸ T) :=
  aeval (Sum.elim (fun a => C (Ideal.Quotient.mk T (X a)))
    (Sum.elim (fun i : Fin r => C (Ideal.Quotient.mk T (-lam i))) (fun k => X k)))

/-- `fwd0` maps a polynomial in `x` to its class modulo `T`, a constant polynomial. -/
theorem fwd0_rename_inl (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ)
    (p : MvPolynomial ξ ℂ) :
    fwd0 (ι := ι) T lam (rename Sum.inl p) = C (Ideal.Quotient.mk T p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply]
    rfl
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X]
    simp [fwd0]

/-- `fwd0` vanishes on `(T, ℓ_1, …, ℓ_r)`. -/
theorem fwd0_eq_zero (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ)
    (g : MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) (hg : g ∈ regIdeal (ι := ι) T lam) :
    fwd0 T lam g = 0 := by
  have hle : regIdeal (ι := ι) T lam ≤ RingHom.ker (fwd0 (ι := ι) T lam).toRingHom := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro t ht
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show fwd0 T lam (rename Sum.inl t) = 0
      rw [fwd0_rename_inl, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      show fwd0 T lam (linForm lam i) = 0
      rw [linForm, map_add, fwd0_rename_inl]
      simp [fwd0]
  exact hle hg

/-- The map of the quotient induced by `fwd0`. -/
def fwd (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) :
    (MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ ⧸ regIdeal (ι := ι) T lam) →ₐ[ℂ]
      MvPolynomial ι (MvPolynomial ξ ℂ ⧸ T) :=
  Ideal.Quotient.liftₐ _ (fwd0 T lam) (fwd0_eq_zero T lam)

/-- The map `ℂ[x]/T → ℂ[x,s]/(T, ℓ_1, …, ℓ_r)` induced by the inclusion of `ℂ[x]`. -/
def coeffHom (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) :
    (MvPolynomial ξ ℂ ⧸ T) →+* (MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ ⧸ regIdeal (ι := ι) T lam) :=
  Ideal.Quotient.lift T
    ((Ideal.Quotient.mk (regIdeal (ι := ι) T lam)).comp
      (rename (Sum.inl : ξ → ξ ⊕ (Fin r ⊕ ι))).toRingHom)
    (fun _ ht => Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ht)))

/-- The map `(ℂ[x]/T)[s_{r+1}, …, s_M] → ℂ[x,s]/(T, ℓ_1, …, ℓ_r)` that is `coeffHom` on the
coefficients and sends `s_k` to the class of `s_k`. -/
def bwd (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) :
    MvPolynomial ι (MvPolynomial ξ ℂ ⧸ T) →ₐ[ℂ]
      (MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ ⧸ regIdeal (ι := ι) T lam) :=
  { eval₂Hom (coeffHom (ι := ι) T lam)
      (fun k => Ideal.Quotient.mk (regIdeal (ι := ι) T lam) (X (Sum.inr (Sum.inr k)))) with
    commutes' := fun z => by
      show eval₂Hom (coeffHom (ι := ι) T lam) _ (algebraMap ℂ _ z) = _
      rw [MvPolynomial.algebraMap_apply, eval₂Hom_C]
      show coeffHom T lam (Ideal.Quotient.mk T (C z)) = _
      rw [coeffHom, Ideal.Quotient.lift_mk]
      show Ideal.Quotient.mk _ (rename Sum.inl (C z)) = _
      rw [rename_C]
      rfl }

theorem bwd_C_mk (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ)
    (p : MvPolynomial ξ ℂ) :
    bwd (ι := ι) T lam (C (Ideal.Quotient.mk T p)) =
      Ideal.Quotient.mk (regIdeal (ι := ι) T lam) (rename Sum.inl p) := by
  show eval₂Hom (coeffHom (ι := ι) T lam) _ (C (Ideal.Quotient.mk T p)) = _
  rw [eval₂Hom_C, coeffHom, Ideal.Quotient.lift_mk]
  rfl

theorem bwd_X (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) (k : ι) :
    bwd (ι := ι) T lam (X k) =
      Ideal.Quotient.mk (regIdeal (ι := ι) T lam) (X (Sum.inr (Sum.inr k))) := by
  show eval₂Hom (coeffHom (ι := ι) T lam) _ (X k) = _
  rw [eval₂Hom_X']

theorem fwd_mk (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ)
    (g : MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) :
    fwd T lam (Ideal.Quotient.mk (regIdeal (ι := ι) T lam) g) = fwd0 T lam g :=
  rfl

/-- The isomorphism `ℂ[x,s]/(T, ℓ_1, …, ℓ_r) ≅ (ℂ[x]/T)[s_{r+1}, …, s_M]` of `ℂ`-algebras, by
`s_i ↦ -λ_i` for `i ≤ r`. -/
def quotEquiv (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ) :
    (MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ ⧸ regIdeal (ι := ι) T lam) ≃ₐ[ℂ]
      MvPolynomial ι (MvPolynomial ξ ℂ ⧸ T) :=
  AlgEquiv.ofAlgHom (fwd T lam) (bwd T lam)
    (by
      have h : ((fwd (ι := ι) T lam).comp (bwd T lam)).toRingHom =
          (AlgHom.id ℂ (MvPolynomial ι (MvPolynomial ξ ℂ ⧸ T))).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
          show fwd T lam (bwd T lam (C (Ideal.Quotient.mk T p))) = C (Ideal.Quotient.mk T p)
          rw [bwd_C_mk, fwd_mk, fwd0_rename_inl]
        · intro k
          show fwd T lam (bwd T lam (X k)) = X k
          rw [bwd_X, fwd_mk]
          simp [fwd0]
      exact AlgHom.ext fun x => RingHom.congr_fun h x)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro v
      show bwd T lam (fwd T lam (Ideal.Quotient.mk _ (X v))) = Ideal.Quotient.mk _ (X v)
      rw [fwd_mk]
      rcases v with a | i | k
      · have e : fwd0 (ι := ι) T lam (X (Sum.inl a)) = C (Ideal.Quotient.mk T (X a)) := by
          simp [fwd0]
        rw [e, bwd_C_mk, rename_X]
      · have e : fwd0 (ι := ι) T lam (X (Sum.inr (Sum.inl i))) =
            C (Ideal.Quotient.mk T (-lam i)) := by
          simp [fwd0]
        rw [e, bwd_C_mk, Ideal.Quotient.eq]
        have e2 : rename Sum.inl (-lam i) - X (Sum.inr (Sum.inl i)) =
            -(linForm lam i : MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) := by
          rw [linForm, map_neg]; ring
        rw [e2]
        exact neg_mem (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
      · have e : fwd0 (ι := ι) T lam (X (Sum.inr (Sum.inr k))) = X k := by
          simp [fwd0]
        rw [e, bwd_X])

/-- `quotEquiv` maps the class of `g` to `fwd0 g`. -/
theorem quotEquiv_mk (T : Ideal (MvPolynomial ξ ℂ)) (lam : Fin r → MvPolynomial ξ ℂ)
    (g : MvPolynomial (ξ ⊕ (Fin r ⊕ ι)) ℂ) :
    quotEquiv T lam (Ideal.Quotient.mk (regIdeal (ι := ι) T lam) g) = fwd0 T lam g :=
  rfl

end Quot

end Low

end

end WGA

end UnionCorr
