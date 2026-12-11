import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Splitting a family by coprime equations

The algebraic operation in Haiman's Lemma 3.3.1 (arXiv:math/0010246v2, pp. 9-10) is to split
the universal family into two disjoint finite families. For coprime equations `p` and `q`
whose product vanishes on a family, the factor ideals are obtained by adjoining `p` and `q`,
respectively. For ordered points, one can use the two products of linear factors in a
coordinate that separates the two blocks.
-/

namespace UnionCorr.Isospectral

section Ideals

variable {B B' : Type*} [CommRing B] [CommRing B']

/-- The part of the family defined by `I` on which the equation `p` vanishes. -/
def addEquation (I : Ideal B) (p : B) : Ideal B :=
  I ⊔ Ideal.span {p}

/-- The chosen equation vanishes in the quotient obtained by adjoining it to the ideal. -/
theorem mem_addEquation (I : Ideal B) (p : B) : p ∈ addEquation I p :=
  (le_sup_right : Ideal.span {p} ≤ addEquation I p) (Ideal.subset_span (Set.mem_singleton p))

/-- Ideals containing a pair of relatively prime elements are comaximal. -/
theorem isCoprime_of_mem {I J : Ideal B} {p q : B}
    (h : IsCoprime p q) (hp : p ∈ I) (hq : q ∈ J) : IsCoprime I J :=
  Ideal.isCoprime_iff_exists.mpr <| by
    obtain ⟨a, b, hab⟩ := h
    exact ⟨a * p, I.mul_mem_left a hp, b * q, J.mul_mem_left b hq, hab⟩

/-- If relatively prime elements have product in an ideal, adjoining each element separately gives
two ideals whose intersection is the original ideal. -/
theorem addEquation_inf_addEquation {I : Ideal B} {p q : B}
    (h : IsCoprime p q) (hpq : p * q ∈ I) :
    addEquation I p ⊓ addEquation I q = I := by
  refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
  rw [← Ideal.mul_eq_inf_of_isCoprime
    (isCoprime_of_mem h (mem_addEquation I p) (mem_addEquation I q))]
  simp only [addEquation, Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
    (sup_le Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem I).mpr hpq))

/-- For ideals containing the respective relatively prime block equations, adjoining the first
equation to their intersection recovers the first ideal. -/
theorem addEquation_inf_eq_left {I J : Ideal B} {p q : B}
    (h : IsCoprime p q) (hp : p ∈ I) (hq : q ∈ J) :
    addEquation (I ⊓ J) p = I := by
  refine le_antisymm (sup_le inf_le_left ((Ideal.span_singleton_le_iff_mem I).mpr hp)) ?_
  intro x hx
  obtain ⟨a, b, hab⟩ := h
  have hxp : x * (a * p) ∈ addEquation (I ⊓ J) p := by
    rw [← mul_assoc]
    exact (addEquation (I ⊓ J) p).mul_mem_left _ (mem_addEquation _ _)
  have hxq : x * (b * q) ∈ I ⊓ J :=
    ⟨I.mul_mem_right _ hx, J.mul_mem_left _ (J.mul_mem_left _ hq)⟩
  have heq : x * (a * p) + x * (b * q) = x := by rw [← mul_add, hab, mul_one]
  rw [← heq]
  exact (addEquation (I ⊓ J) p).add_mem hxp
    ((le_sup_left : I ⊓ J ≤ addEquation (I ⊓ J) p) hxq)

/-- Disjoint splitting and union are inverse operations on ideals with the indicated equations. -/
def splitIdealEquiv {p q : B} (h : IsCoprime p q) :
    {I : Ideal B // p * q ∈ I} ≃ {I : Ideal B // p ∈ I} × {J : Ideal B // q ∈ J} where
  toFun I := (⟨addEquation I.1 p, mem_addEquation I.1 p⟩,
    ⟨addEquation I.1 q, mem_addEquation I.1 q⟩)
  invFun IJ := ⟨IJ.1.1 ⊓ IJ.2.1, Ideal.mem_inf.mpr
    ⟨IJ.1.1.mul_mem_right _ IJ.1.2, IJ.2.1.mul_mem_left _ IJ.2.2⟩⟩
  left_inv I := Subtype.ext (addEquation_inf_addEquation h I.2)
  right_inv IJ := Prod.ext
    (Subtype.ext (addEquation_inf_eq_left h IJ.1.2 IJ.2.2))
    (Subtype.ext (by
      change addEquation (IJ.1.1 ⊓ IJ.2.1) q = IJ.2.1
      rw [inf_comm]
      exact addEquation_inf_eq_left h.symm IJ.2.2 IJ.1.2))

/-- Extension along a ring map commutes with adjoining one equation to an ideal. -/
theorem map_addEquation (f : B →+* B') (I : Ideal B) (p : B) :
    Ideal.map f (addEquation I p) = addEquation (Ideal.map f I) (f p) := by
  rw [addEquation, Ideal.map_sup, Ideal.map_span, Set.image_singleton, addEquation]

/-- Taking the disjoint union of two comaximal quotients commutes with extension of ideals. -/
theorem map_inf_of_isCoprime (f : B →+* B') {I J : Ideal B} (h : IsCoprime I J) :
    Ideal.map f (I ⊓ J) = Ideal.map f I ⊓ Ideal.map f J := by
  have hf : IsCoprime (Ideal.map f I) (Ideal.map f J) :=
    Ideal.isCoprime_iff_sup_eq.mpr <| by rw [← Ideal.map_sup, h.sup_eq, Ideal.map_top]
  rw [← Ideal.mul_eq_inf_of_isCoprime h, ← Ideal.mul_eq_inf_of_isCoprime hf, Ideal.map_mul]

/-- If the support of `I` is contained in the union of the disjoint supports of `L` and `M`,
there are coprime equations for the two restrictions whose product vanishes on `I`. -/
theorem exists_disjointEquations {I L M : Ideal B} (hc : IsCoprime L M)
    (h : L ⊓ M ≤ I.radical) :
    ∃ p ∈ L, ∃ q ∈ M, IsCoprime p q ∧ p * q ∈ I := by
  obtain ⟨p, hp, q, hq, hsum⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hpq : p * q ∈ I.radical := h (Ideal.mem_inf.mpr
    ⟨L.mul_mem_right q hp, M.mul_mem_left p hq⟩)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hpq
  have hc' : IsCoprime p q := ⟨1, 1, by simpa only [one_mul] using hsum⟩
  refine ⟨p ^ (n + 1), L.pow_mem_of_mem hp _ (Nat.succ_pos n),
    q ^ (n + 1), M.pow_mem_of_mem hq _ (Nat.succ_pos n), hc'.pow, ?_⟩
  rw [← mul_pow, pow_succ]
  exact I.mul_mem_right _ hn

/-- Adjoining one equation and taking the radical gives the same ideal if the original ideal is
replaced by its radical first. -/
private theorem radical_addEquation (I : Ideal B) (p : B) :
    (addEquation I p).radical = (addEquation I.radical p).radical := by
  unfold addEquation
  conv_lhs => rw [Ideal.radical_sup]
  conv_rhs => rw [Ideal.radical_sup, Ideal.radical_idem]

/-- If the support of `I` is the union of two disjoint supports, there is exactly one
ordered decomposition of `I` with the specified supports. The quotients need not be reduced. -/
theorem existsUnique_disjointFactors_of_radical {I L M : Ideal B} (hc : IsCoprime L M)
    (h : I.radical = L.radical ⊓ M.radical) :
    ∃! JK : Ideal B × Ideal B, JK.1 ⊓ JK.2 = I ∧
      JK.1.radical = L.radical ∧ JK.2.radical = M.radical := by
  obtain ⟨p, hp, q, hq, hpq, hprod⟩ := exists_disjointEquations hc
    (show L ⊓ M ≤ I.radical from h ▸ inf_le_inf Ideal.le_radical Ideal.le_radical)
  let J := addEquation I p
  let K := addEquation I q
  have hJ : J.radical = L.radical := by
    change (addEquation I p).radical = _
    rw [radical_addEquation, h, addEquation_inf_eq_left hpq (Ideal.le_radical hp)
      (Ideal.le_radical hq), Ideal.radical_idem]
  have hK : K.radical = M.radical := by
    change (addEquation I q).radical = _
    rw [radical_addEquation, h, inf_comm, addEquation_inf_eq_left hpq.symm (Ideal.le_radical hq)
      (Ideal.le_radical hp), Ideal.radical_idem]
  have hJK : J ⊓ K = I := addEquation_inf_addEquation hpq hprod
  refine ⟨(J, K), ⟨hJK, hJ, hK⟩, ?_⟩
  rintro ⟨J', K'⟩ ⟨hJK', hJ', hK'⟩
  change J' ⊓ K' = I at hJK'
  change J'.radical = L.radical at hJ'
  change K'.radical = M.radical at hK'
  have hp' : p ∈ (J ⊓ J').radical := by
    rw [Ideal.radical_inf, hJ, hJ']
    exact Ideal.mem_inf.mpr ⟨Ideal.le_radical hp, Ideal.le_radical hp⟩
  have hq' : q ∈ (K ⊓ K').radical := by
    rw [Ideal.radical_inf, hK, hK']
    exact Ideal.mem_inf.mpr ⟨Ideal.le_radical hq, Ideal.le_radical hq⟩
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hp'
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hq'
  obtain ⟨hmJ, hmJ'⟩ := Ideal.mem_inf.mp hm
  obtain ⟨hnK, hnK'⟩ := Ideal.mem_inf.mp hn
  have hpq' : IsCoprime (p ^ m) (q ^ n) := hpq.pow
  have hl : ∀ {A₁ A₂ : Ideal B}, A₁ ⊓ A₂ = I → p ^ m ∈ A₁ → q ^ n ∈ A₂ →
      addEquation I (p ^ m) = A₁ := fun hi ha hb =>
    hi ▸ addEquation_inf_eq_left hpq' ha hb
  have hr : ∀ {A₁ A₂ : Ideal B}, A₁ ⊓ A₂ = I → p ^ m ∈ A₁ → q ^ n ∈ A₂ →
      addEquation I (q ^ n) = A₂ := fun hi ha hb => by
    rw [← hi, inf_comm]
    exact addEquation_inf_eq_left hpq'.symm hb ha
  exact Prod.ext ((hl hJK' hmJ' hnK').symm.trans (hl hJK hmJ hnK))
    ((hr hJK' hmJ' hnK').symm.trans (hr hJK hmJ hnK))

variable (A : Type*) [CommRing A] [Algebra A B]

/-- Chinese remainder isomorphism for the coordinate ring of a disjoint union. -/
noncomputable def quotientInfAlgEquiv (I J : Ideal B) (h : IsCoprime I J) :
    (B ⧸ I ⊓ J) ≃ₐ[A] (B ⧸ I) × (B ⧸ J) :=
  { Ideal.quotientInfEquivQuotientProd I J h with
    commutes' := fun a => by
      apply Prod.ext
      · exact Ideal.quotientInfEquivQuotientProd_fst I J h (Ideal.Quotient.mk _ (algebraMap A B a))
      · exact Ideal.quotientInfEquivQuotientProd_snd I J h (Ideal.Quotient.mk _ (algebraMap A B a)) }

/-- The Chinese remainder isomorphism sends a polynomial class modulo the intersection to its
residue class in each factor. -/
@[simp]
theorem quotientInfAlgEquiv_mk (I J : Ideal B) (h : IsCoprime I J) (b : B) :
    quotientInfAlgEquiv A I J h (Ideal.Quotient.mk _ b) =
      (Ideal.Quotient.mk I b, Ideal.Quotient.mk J b) :=
  Prod.ext (Ideal.quotientInfEquivQuotientProd_fst I J h _)
    (Ideal.quotientInfEquivQuotientProd_snd I J h _)

/-- The algebra of the family is the product of the algebras of its two restrictions. -/
noncomputable def splitQuotientAlgEquiv (I : Ideal B) {p q : B}
    (h : IsCoprime p q) (hpq : p * q ∈ I) :
    (B ⧸ I) ≃ₐ[A] (B ⧸ addEquation I p) × (B ⧸ addEquation I q) :=
  (Ideal.quotientEquivAlgOfEq A (addEquation_inf_addEquation h hpq).symm).trans
    (quotientInfAlgEquiv A _ _ (isCoprime_of_mem h (mem_addEquation I p) (mem_addEquation I q)))

/-- After splitting by two relatively prime equations, the two components of a quotient class are
obtained by reducing the same representative. -/
@[simp]
theorem splitQuotientAlgEquiv_mk (I : Ideal B) {p q : B} (h : IsCoprime p q)
    (hpq : p * q ∈ I) (b : B) :
    splitQuotientAlgEquiv A I h hpq (Ideal.Quotient.mk I b) =
      (Ideal.Quotient.mk (addEquation I p) b, Ideal.Quotient.mk (addEquation I q) b) := by
  rw [splitQuotientAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    quotientInfAlgEquiv_mk]

end Ideals

section OrderedPoints

open MvPolynomial

variable {R : Type*} [CommRing R]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The product of the equations for the coordinate values of one block of ordered points. -/
noncomputable def blockEquation (h : MvPolynomial (Fin 2) R) (P : ι → Fin 2 → R) :
    MvPolynomial (Fin 2) R :=
  ∏ i, (h - C (eval (P i) h))

/-- The block equation vanishes at every point used to form it, since the corresponding factor
vanishes there. -/
theorem eval_blockEquation (h : MvPolynomial (Fin 2) R) (P : ι → Fin 2 → R) (i : ι) :
    eval (P i) (blockEquation h P) = 0 := by
  classical
  rw [blockEquation, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_sub, eval_C, sub_self]

/-- The equation for concatenated tuples is the product of their block equations. -/
theorem blockEquation_sumElim (h : MvPolynomial (Fin 2) R)
    (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R) :
    blockEquation h (Sum.elim P Q) = blockEquation h P * blockEquation h Q := by
  simp only [blockEquation, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Evaluation commutes with applying a ring map to both coefficients and point coordinates. -/
theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (P : Fin 2 → R)
    (h : MvPolynomial (Fin 2) R) :
    f (eval P h) = eval (f ∘ P) (MvPolynomial.map f h) := by
  have he : f.comp (eval P) = (eval (f ∘ P)).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [Function.comp_apply]
  exact RingHom.congr_fun he h

/-- Base change preserves the block equation used to separate the ordered points. -/
theorem map_blockEquation {S : Type*} [CommRing S] (f : R →+* S) (h : MvPolynomial (Fin 2) R)
    (P : ι → Fin 2 → R) :
    MvPolynomial.map f (blockEquation h P) =
      blockEquation (MvPolynomial.map f h) (fun i => f ∘ P i) := by
  simp only [blockEquation, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub, map_C, map_eval f (P i) h]

/-- The ideal of a cluster restriction commutes with coefficient extension, including the
extension of the equation for the cluster. -/
theorem map_clusterIdeal {S : Type*} [CommRing S] (f : R →+* S)
    (I : Ideal (MvPolynomial (Fin 2) R)) (h : MvPolynomial (Fin 2) R) (P : ι → Fin 2 → R) :
    Ideal.map (MvPolynomial.map f) (addEquation I (blockEquation h P)) =
      addEquation (Ideal.map (MvPolynomial.map f) I)
        (blockEquation (MvPolynomial.map f h) (fun i => f ∘ P i)) := by
  rw [map_addEquation, map_blockEquation]

/-- If the values of a coordinate on opposite blocks differ by units, the two block equations
are coprime. No distinction between points within either block is needed. -/
theorem isCoprime_blockEquation (h : MvPolynomial (Fin 2) R)
    (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (hsep : ∀ i j, IsUnit (eval (P i) h - eval (Q j) h)) :
    IsCoprime (blockEquation h P) (blockEquation h Q) := by
  unfold blockEquation
  apply IsCoprime.prod_left (s := fun i => h - C (eval (P i) h))
  intro i _
  apply IsCoprime.prod_right (s := fun j => h - C (eval (Q j) h))
  intro j _
  obtain ⟨b, hb⟩ := ((hsep i j).map (C : R →+* MvPolynomial (Fin 2) R)).exists_left_inv
  refine ⟨-b, b, ?_⟩
  rw [map_sub] at hb
  calc
    -b * (h - C (eval (P i) h)) + b * (h - C (eval (Q j) h)) =
        b * (C (eval (P i) h) - C (eval (Q j) h)) := by ring
    _ = 1 := hb

end OrderedPoints

end UnionCorr.Isospectral
