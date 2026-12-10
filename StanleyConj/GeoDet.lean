import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Complex.Basic

/-!
# Irreducibility of the generic determinant

The determinant of the generic `n × n` matrix over `ℂ`, as a polynomial in its `n ^ 2` entries,
is irreducible (`Geo.irreducible_det`). The statement is classical, and no source is cited for it.
The proof here is elementary and uses standard axioms only. It is used in `GeoNLemmas.lean` and
`GeoPLemmas.lean`.

The variable `(j, i)` is the entry in row `j` and column `i`. The proof uses three facts about the
determinant `D`: every variable occurs in `D`, `D` has degree at most `1` in each variable, and
`∂_w ∂_v D = 0` when `v` and `w` lie in one row or in one column. If `D = f * g` with
both factors nonconstant, then additivity of degrees makes the variables of `f` and of `g`
disjoint, and there are `a` in `f` and `b` in `g` in one row or one column. Then
`∂_b ∂_a D = ∂_a f * ∂_b g ≠ 0`, a contradiction.
-/

open MvPolynomial

namespace Geo

namespace DetIrr

section General

variable {σ : Type*}

/-- A variable that occurs in `f` has positive degree in `f`. -/
lemma one_le_degreeOf_of_mem_vars {R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {v : σ}
    (h : v ∈ f.vars) : 1 ≤ degreeOf v f := by
  obtain ⟨m, hm, hv⟩ := (mem_vars_iff_mem_support v).1 h
  exact (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)).trans
    (monomial_le_degreeOf v hm)

/-- The coefficients of `X v * ∂_v f`. -/
lemma coeff_X_mul_pderiv {R : Type*} [CommSemiring R] (v : σ) (m : σ →₀ ℕ)
    (f : MvPolynomial σ R) : coeff m (X v * pderiv v f) = (m v : R) * coeff m f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h; simp [nsmul_eq_mul]
    · simp
  | add p q hp hq => rw [map_add, mul_add, coeff_add, hp, hq, coeff_add, mul_add]

/-- Over `ℂ`, the partial derivative in a variable that occurs in `f` is nonzero. -/
lemma pderiv_ne_zero_of_mem_vars {f : MvPolynomial σ ℂ} {v : σ} (h : v ∈ f.vars) :
    pderiv v f ≠ 0 := by
  obtain ⟨m, hm, hv⟩ := (mem_vars_iff_mem_support v).1 h
  intro h0
  have := coeff_X_mul_pderiv v m f
  rw [h0, mul_zero, coeff_zero] at this
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Finsupp.mem_support_iff.1 hv)) (mem_support_iff.1 hm)
    this.symm

/-- A variable that does not occur in `f` does not occur in `∂_a f`. -/
lemma not_mem_vars_pderiv {R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {a b : σ}
    (hb : b ∉ f.vars) : b ∉ (pderiv a f).vars := by
  by_cases hab : a = b
  · subst hab
    rw [pderiv_eq_zero_of_notMem_vars hb, vars_0]
    exact Finset.notMem_empty _
  · obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range f
      (Subtype.val : {u // u ≠ b} → σ) Subtype.val_injective
      (fun u hu => ⟨⟨u, ne_of_mem_of_not_mem hu hb⟩, rfl⟩)
    rw [show a = ((⟨a, hab⟩ : {u // u ≠ b}) : σ) from rfl,
      pderiv_rename Subtype.val_injective]
    intro h
    obtain ⟨c, -, hc⟩ := mem_vars_rename _ _ h
    exact c.2 hc

/-- A nonzero polynomial over `ℂ` without variables is a unit. -/
lemma isUnit_of_vars_eq_empty {f : MvPolynomial σ ℂ} (hf : f ≠ 0) (h : f.vars = ∅) :
    IsUnit f := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range f (Empty.elim : Empty → σ)
    (fun a => a.elim) (by simp [h])
  rw [q.eq_C_of_isEmpty, rename_C] at hf ⊢
  exact (Ne.isUnit fun h0 => hf (by rw [h0, C_0])).map C

/-- In `MvPolynomial (Fin (N + 1)) ℂ`, degrees in the variable `0` add. -/
lemma degreeOf_zero_mul {N : ℕ} {f g : MvPolynomial (Fin (N + 1)) ℂ} (hf : f ≠ 0)
    (hg : g ≠ 0) : degreeOf 0 (f * g) = degreeOf 0 f + degreeOf 0 g := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, map_mul,
    Polynomial.natDegree_mul]
  · exact (EmbeddingLike.map_ne_zero_iff).2 hf
  · exact (EmbeddingLike.map_ne_zero_iff).2 hg

/-- Over `ℂ`, degrees in one variable add. -/
lemma degreeOf_mul_eq [Fintype σ] [DecidableEq σ] (v : σ) {f g : MvPolynomial σ ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) : degreeOf v (f * g) = degreeOf v f + degreeOf v g := by
  haveI : Nonempty σ := ⟨v⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card σ = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e₀ : σ ≃ Fin (N + 1) := (Fintype.equivFin σ).trans (finCongr hN)
  let e : σ ≃ Fin (N + 1) := e₀.trans (Equiv.swap (e₀ v) 0)
  have he : e v = 0 := by simp [e]
  have key : ∀ p : MvPolynomial σ ℂ, degreeOf v p = degreeOf 0 (rename e p) := fun p => by
    rw [← he, degreeOf_rename_of_injective e.injective]
  have hinj : ∀ p : MvPolynomial σ ℂ, p ≠ 0 → rename e p ≠ 0 := fun p hp h0 =>
    hp (rename_injective e e.injective (by rw [h0, map_zero]))
  rw [key, key f, key g, map_mul, degreeOf_zero_mul (hinj f hf) (hinj g hg)]

end General

/-- The determinant of the generic `n × n` matrix over `ℂ`. The variable `(j, i)` is the entry in
row `j` and column `i`. -/
noncomputable def genDet (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  Matrix.det (Matrix.of fun j i : Fin n => (X (j, i) : MvPolynomial (Fin n × Fin n) ℂ))

/-- The Leibniz expansion of `genDet n`. -/
lemma genDet_eq (n : ℕ) : genDet n = ∑ π : Equiv.Perm (Fin n),
    C ((Equiv.Perm.sign π : ℤ) : ℂ) *
      ∏ i, (X (π i, i) : MvPolynomial (Fin n × Fin n) ℂ) := by
  rw [genDet, Matrix.det_apply']
  simp only [map_intCast, Matrix.of_apply]

lemma mem_vars_prod {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)} {u : Fin n × Fin n}
    (h : u ∈ (∏ i ∈ s, (X (π i, i) : MvPolynomial (Fin n × Fin n) ℂ)).vars) :
    ∃ i ∈ s, u = (π i, i) := by
  classical
  have := vars_prod _ h
  simpa only [Finset.mem_biUnion, vars_X, Finset.mem_singleton] using this

/-- `genDet n` has degree at most `1` in each variable. -/
lemma degreeOf_genDet_le (n : ℕ) (v : Fin n × Fin n) : degreeOf v (genDet n) ≤ 1 := by
  classical
  rw [genDet_eq]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  simp only [degreeOf_X]
  calc ∑ i, (if v = (π i, i) then 1 else 0)
      ≤ ∑ i : Fin n, (if i = v.2 then 1 else 0) :=
        Finset.sum_le_sum fun i _ => by
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (by rw [h1])).elim
          · exact Nat.zero_le _
          · exact le_rfl
    _ = 1 := by simp

/-- Every variable occurs in `genDet n`. -/
lemma mem_vars_genDet (n : ℕ) (v : Fin n × Fin n) : v ∈ (genDet n).vars := by
  classical
  by_contra hv
  let τ := Equiv.swap v.1 v.2
  let x : Fin n × Fin n → ℂ := fun p => if τ p.1 = p.2 then 1 else 0
  have h1 : eval x (genDet n) = ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
    rw [genDet, RingHom.map_det, ← Matrix.det_permutation τ]
    congr 1
    ext j i
    simp [x, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, RingHom.mapMatrix_apply,
      Equiv.toPEquiv_apply]
  have h2 : eval (Function.update x v 0) (genDet n) = 0 := by
    rw [genDet, RingHom.map_det]
    apply Matrix.det_eq_zero_of_row_eq_zero v.1
    intro i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X]
    by_cases hi : i = v.2
    · subst hi
      rw [Prod.mk.eta]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (fun h => hi (congrArg Prod.snd h))]
      simp only [x, τ, Equiv.swap_apply_left]
      exact if_neg (Ne.symm hi)
  have h3 : eval x (genDet n) = eval (Function.update x v 0) (genDet n) := by
    refine hom_congr_vars (RingHom.ext fun a => by simp) (fun i hi _ => ?_) rfl
    rw [eval_X, eval_X, Function.update_of_ne (ne_of_mem_of_not_mem hi hv)]
  rw [h1, h2] at h3
  exact Int.cast_ne_zero.2 (Units.ne_zero _) h3

/-- If `v` and `w` lie in one row or in one column, then `∂_w ∂_v genDet n = 0`. -/
lemma pderiv_pderiv_genDet (n : ℕ) {v w : Fin n × Fin n} (hadj : v.1 = w.1 ∨ v.2 = w.2) :
    pderiv w (pderiv v (genDet n)) = 0 := by
  classical
  rw [genDet_eq, map_sum, map_sum]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [pderiv_C_mul, pderiv_C_mul]
  suffices h : pderiv w (pderiv v
      (∏ i, (X (π i, i) : MvPolynomial (Fin n × Fin n) ℂ))) = 0 by rw [h, mul_zero]
  by_cases hv : v ∈ (∏ i, (X (π i, i) : MvPolynomial (Fin n × Fin n) ℂ)).vars
  · obtain ⟨c, -, rfl⟩ := mem_vars_prod hv
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (X (π i, i) : MvPolynomial _ ℂ))
      (Finset.mem_univ c)]
    have hr : ∀ u ∈ (∏ i ∈ Finset.univ.erase c,
        (X (π i, i) : MvPolynomial (Fin n × Fin n) ℂ)).vars, u.2 ≠ c ∧ u.1 ≠ π c := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_vars_prod hu
      have hic := Finset.ne_of_mem_erase hi
      exact ⟨hic, fun h => hic (π.injective h)⟩
    rw [pderiv_mul, pderiv_X_self, one_mul,
      pderiv_eq_zero_of_notMem_vars (fun h => (hr _ h).1 rfl), mul_zero, add_zero]
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨h1, h2⟩ := hr w h
    rcases hadj with h | h
    · exact h2 h.symm
    · exact h1 h.symm
  · rw [pderiv_eq_zero_of_notMem_vars hv, map_zero]

end DetIrr

open DetIrr in
/-- For `n ≥ 1`, the determinant of the generic `n × n` matrix over `ℂ` is irreducible. -/
theorem irreducible_det (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (Matrix.det
      (fun j i : Fin n => (MvPolynomial.X (j, i) : MvPolynomial (Fin n × Fin n) ℂ))) := by
  classical
  change Irreducible (genDet n)
  have v0 : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hD0 : genDet n ≠ 0 := fun h => by
    have := mem_vars_genDet n v0
    rw [h, vars_0] at this
    exact Finset.notMem_empty _ this
  refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · obtain ⟨u, hu⟩ := hu.exists_right_inv
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu
      exact zero_ne_one hu
    have h := degreeOf_mul_eq v0 hD0 hu0
    rw [hu, ← C_1, degreeOf_C] at h
    have := one_le_degreeOf_of_mem_vars (mem_vars_genDet n v0)
    omega
  · have hf : f ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hfg
      exact hD0 hfg
    have hg : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hfg
      exact hD0 hfg
    have hdisj : ∀ v, v ∈ f.vars → v ∉ g.vars := fun v hvf hvg => by
      have h := degreeOf_genDet_le n v
      rw [hfg, degreeOf_mul_eq v hf hg] at h
      have := one_le_degreeOf_of_mem_vars hvf
      have := one_le_degreeOf_of_mem_vars hvg
      omega
    have hcross : ∀ a b, a ∈ f.vars → b ∈ g.vars → a.1 = b.1 ∨ a.2 = b.2 → False := by
      -- `∂_b ∂_a (f * g) = ∂_a f * ∂_b g`, which is nonzero
      intro a b ha hb hadj
      have hbf : b ∉ f.vars := fun h => hdisj b h hb
      have h := pderiv_pderiv_genDet n hadj
      rw [hfg, pderiv_mul, pderiv_eq_zero_of_notMem_vars (hdisj a ha), mul_zero, add_zero,
        pderiv_mul, pderiv_eq_zero_of_notMem_vars (not_mem_vars_pderiv hbf), zero_mul,
        zero_add] at h
      exact mul_ne_zero (pderiv_ne_zero_of_mem_vars ha) (pderiv_ne_zero_of_mem_vars hb) h
    by_cases hfv : f.vars = ∅
    · exact Or.inl (isUnit_of_vars_eq_empty hf hfv)
    by_cases hgv : g.vars = ∅
    · exact Or.inr (isUnit_of_vars_eq_empty hg hgv)
    exfalso
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hfv
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hgv
    have hu : (v.1, w.2) ∈ (f * g).vars := by
      rw [← hfg]
      exact mem_vars_genDet n _
    rcases Finset.mem_union.1 (vars_mul f g hu) with hu | hu
    · exact hcross (v.1, w.2) w hu hw (Or.inr rfl)
    · exact hcross v (v.1, w.2) hv hu (Or.inl rfl)

end Geo
