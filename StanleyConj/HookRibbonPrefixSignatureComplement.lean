import StanleyConj.HookRibbonPrefixSignatureFlags

/-!
# Complementary minors over the generic polynomial ring

Section 3 of `prefix_count.md` at `6ea539c`. Use the scalar-product
block identity of `HookRibbonPivotMinors` with the original matrix first
and its adjugate second. Taking leading exponents cancels a full
determinant diagonal without introducing a division in the ring.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial Matrix

variable {n l : ℕ} {E : Type}

/-- The block identity needed from `Pivot.block_minor`, specialized
to a polynomial ring. The interface keeps this module independent
of the pivot section and grading dependencies. -/
def BlockIdentity (E : Type) : Prop :=
  ∀ {k l : ℕ} (A B : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) (MvPolynomial E ℂ))
    (t : MvPolynomial E ℂ), A * B = t • 1 →
    A.toBlocks₁₁.det * t ^ l = A.det * B.toBlocks₂₂.det

/-- Multiplication by the sign of a permutation preserves both
nonvanishing and the leading exponent. -/
theorem sign_degree {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (m : MonomialOrder.{0,0} E) {p : MvPolynomial E ℂ} (hp : p ≠ 0) :
    ((Equiv.Perm.sign σ : ℤ) : MvPolynomial E ℂ) * p ≠ 0 ∧
      m.degree (((Equiv.Perm.sign σ : ℤ) : MvPolynomial E ℂ) * p) = m.degree p := by
  have ne : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial E ℂ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign σ).ne_zero
  refine ⟨mul_ne_zero ne hp,?_⟩
  rw [m.degree_mul ne hp,← map_intCast (C : ℂ →+* MvPolynomial E ℂ),m.degree_C,zero_add]

/-- Independent changes of row and column order preserve the leading
exponent of a nonzero determinant. -/
theorem reorder_degree {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : MonomialOrder.{0,0} E) (A : Matrix κ κ (MvPolynomial E ℂ))
    (e f : ι ≃ κ) (hn : A.det ≠ 0) :
    (A.submatrix e f).det ≠ 0 ∧ m.degree (A.submatrix e f).det = m.degree A.det := by
  let σ := f.trans e.symm
  have eq : (A.submatrix e f).det =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial E ℂ) * A.det := by
    rw [← det_submatrix_equiv_self e A,← det_permute',submatrix_submatrix]
    have : (⇑e ∘ ⇑σ) = ⇑f := by funext i; simp [σ]
    rw [this,Function.comp_id]
  rw [eq]
  exact sign_degree σ m hn

/-- Concatenate disjoint injective lists with complementary lengths
to enumerate the full set of indices. -/
def appendEquiv {k : ℕ} (h : k+l = n) {x : Fin k → Fin n} {y : Fin l → Fin n}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (dis : ∀ i j, x i ≠ y j) : Fin k ⊕ Fin l ≃ Fin n :=
  Equiv.ofBijective (Sum.elim x y) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hx.sumElim hy dis,by simp [h]⟩)

/-- The row enumeration with the complement first and the given
increasing row list second. -/
def withComplement (S : Finset (Fin n)) (hs : S.card = l) (h : l ≤ n) :
    Fin (n-l) ⊕ Fin l ≃ Fin n :=
  appendEquiv (Nat.sub_add_cancel h)
    (Sᶜ.orderEmbOfFin (show Sᶜ.card = n-l by rw [card_compl,hs,Fintype.card_fin])).injective
    (S.orderEmbOfFin hs).injective (by
      intro i j he
      have e := orderEmbOfFin_mem Sᶜ
        (show Sᶜ.card = n-l by rw [card_compl,hs,Fintype.card_fin]) i
      rw [he] at e
      exact mem_compl.mp e (orderEmbOfFin_mem _ _ _))

/-- The first n−l indices followed by the last l in reverse order. -/
def withLast (h : l ≤ n) : Fin (n-l) ⊕ Fin l ≃ Fin n :=
  appendEquiv (Nat.sub_add_cancel h)
    (x := Fin.castLE (Nat.sub_le n l)) (by intro i j e; exact Fin.ext (congrArg (@Fin.val n) e))
    (pick_injective true h) (by
      intro i j e
      have v := congrArg Fin.val e
      simp [pick,index] at v
      omega)

/-- **Adjugate flag.** For a minor of positive size l using the last
l indices of the transposed adjugate, the leading exponent is the
complementary flag plus l−1 full determinant diagonals. -/
theorem adjugate_leading (blockId : BlockIdentity (Param n))
    {m : MonomialOrder.{0,0} (Param n)} (hm : PrefersFlags n m) (s : Bool)
    (S : Finset (Fin n)) (hs : S.card = l) (hl : 0 < l) (h : l ≤ n) :
    let f := ((factor n true s).submatrix (S.orderEmbOfFin hs) (pick true h)).det
    f ≠ 0 ∧ m.degree f = flag s Sᶜ + (l-1) • flag s univ := by
  let G := generic n s
  let e := withComplement S hs h
  let f := withLast h
  let A := G.submatrix e f
  let B := G.adjugate.submatrix f e
  have eq : A * B = G.det • 1 := by
    rw [show A * B = _ from submatrix_mul_equiv G G.adjugate e f e,mul_adjugate]
    change G.det • ((1 : Matrix (Fin n) (Fin n) (MvPolynomial (Param n) ℂ)).submatrix e e) = _
    rw [submatrix_one_equiv]
  have prod := blockId A B G.det eq
  obtain ⟨gn,gd⟩ := generic_leading hm s
  obtain ⟨an,ad⟩ := reorder_degree m G e f gn
  have hc : Sᶜ.card = n-l := by rw [card_compl,hs,Fintype.card_fin]
  have x : A.toBlocks₁₁.det ≠ 0 ∧ m.degree A.toBlocks₁₁.det = flag s Sᶜ :=
    flag_leading hm s Sᶜ hc (Nat.sub_le n l)
  have hn : B.toBlocks₂₂.det ≠ 0 :=
    right_ne_zero_of_mul (show A.det * B.toBlocks₂₂.det ≠ 0 by
      rw [← prod]; exact mul_ne_zero x.1 (pow_ne_zero _ gn))
  have degree := congrArg m.degree prod
  rw [m.degree_mul x.1 (pow_ne_zero _ gn),m.degree_pow,m.degree_mul an hn,x.2,ad] at degree
  change flag s Sᶜ + l • m.degree (generic n s).det =
    m.degree (generic n s).det + m.degree B.toBlocks₂₂.det at degree
  rw [gd] at degree
  have d : m.degree B.toBlocks₂₂.det = flag s Sᶜ + (l-1) • flag s univ := by
    apply add_left_cancel (a := flag s univ)
    rw [← degree]
    have z : l • flag s (univ : Finset (Fin n)) =
        (l-1) • flag s univ + flag s univ := by
      rw [← succ_nsmul,Nat.sub_add_cancel hl]
    rw [z,← add_assoc,add_comm _ (flag s univ)]
  have be : ((factor n true s).submatrix (S.orderEmbOfFin hs) (pick true h)).det =
      B.toBlocks₂₂.det := by
    rw [← det_transpose,transpose_submatrix]
    simp only [factor,↓reduceIte,transpose_transpose]
    rfl
  dsimp only
  rw [be]
  exact ⟨hn,d⟩

end SymFun.HookRibbon.Circular.PrefixSignature
