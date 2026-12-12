import StanleyConj.JackOrbitMinimum

/-!
# The squarefree coefficient before symmetrization

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 4.8 and Corollary 4.9,
pp. 9–10. Here we compute the contribution of the weakly increasing shape directly from
fillings. When the number of variables equals the number of cells, the first column is forced
and the unused labels can be placed freely in the remaining cells.
-/

noncomputable section
open scoped Classical
open KnopInterp JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n : ℕ} {a : Fin n → ℕ}

/-- Cells of the composition outside the first column. -/
abbrev NoninitialBox (a : Fin n → ℕ) := {s : Box a // s.2.val ≠ 0}

/-- Indices of empty rows, available as labels after the first column is filled. -/
abbrev EmptyRow (a : Fin n → ℕ) := {i : Fin n // a i = 0}

/-- The product of twisted hooks outside the first column, as in the
coefficient comparison in Knop–Sahi, Theorem 4.8. -/
def restHooks (a : Fin n → ℕ) : K :=
  ∏ s : Box a, if s.2.val = 0 then 1 else hook a s.1 s.2.val

/-- Noninitial cells and unused labels are equinumerous when the number
of variables is the total degree. -/
private theorem card_rest (hs : size a = n) :
    Fintype.card (NoninitialBox a) = Fintype.card (EmptyRow a) := by
  let e : {s : Box a // s.2.val = 0} ≃ {i : Fin n // a i ≠ 0} :=
    { toFun := fun s => ⟨s.val.1, Nat.ne_of_gt (Nat.zero_lt_of_lt s.val.2.isLt)⟩
      invFun := fun i => ⟨⟨i.val,⟨0,Nat.pos_of_ne_zero i.prop⟩⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,h⟩
        exact Subtype.ext (congrArg (Sigma.mk i) (Fin.ext h.symm))
      right_inv := fun _ => rfl }
  have hbox : Fintype.card (Box a) = n := by simpa [Box,Fintype.card_sigma,size] using hs
  rw [show Fintype.card (NoninitialBox a) = _ from
      Fintype.card_subtype_compl (fun s : Box a => s.2.val = 0),
    Fintype.card_congr e, hbox, Fintype.card_subtype_compl (fun i => a i = 0), Fintype.card_fin]
  exact Nat.sub_sub_self (by simpa using Fintype.card_subtype_le (fun i => a i = 0))

/-- Complete the row labels in column zero with the given bijection on the rest. -/
private def fill (e : NoninitialBox a ≃ EmptyRow a) (s : Box a) : Fin n :=
  if h : s.2.val = 0 then s.1 else (e ⟨s,h⟩).val

/-- The two kinds of cells have disjoint label sets and each set of labels
is used injectively. -/
private theorem fill_injective (e : NoninitialBox a ≃ EmptyRow a) :
    Function.Injective (fill e) := by
  intro s t h
  unfold fill at h
  split_ifs at h with hs ht ht
  · rcases s with ⟨i,j⟩
    rcases t with ⟨k,l⟩
    change i = k at h
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext (hs.trans ht.symm))
  · have hz : a s.1 = 0 := h.symm ▸ (e ⟨t,ht⟩).prop
    have := s.2.isLt
    omega
  · have hz : a t.1 = 0 := h ▸ (e ⟨s,hs⟩).prop
    have := t.2.isLt
    omega
  · exact congrArg Subtype.val (e.injective (Subtype.ext h))

/-- If `a` is weakly increasing, every filling of nonzero weight labels its first column by
the row indices. These labels form a permutation of the occupied row indices, and none is less
than its own row index. -/
theorem first_column_eq_row (ha : Monotone a) {T : Box a → Fin n} (hn : coeff0 T ≠ 0)
    (s : Box a) (hs : s.2.val = 0) : T s = s.1 := by
  obtain ⟨hp,hz⟩ := (coeff0_ne_iff T).mp hn
  let I := {i : Fin n // 0 < a i}
  let b : I → Box a := fun i => ⟨i.val,⟨0,i.prop⟩⟩
  let p : I → I := fun i => ⟨T (b i),i.prop.trans_le (ha (hz (b i) rfl))⟩
  have hi : Function.Injective p := fun i j he =>
    Subtype.ext (congrArg Sigma.fst (hp.same_col (s := b i) (t := b j)
      (congrArg Subtype.val he) rfl))
  let e := Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩
  have he := (sum_eq_sum_iff_of_le (s := univ)
    (f := fun i : I => i.val.val) (g := fun i : I => (e i).val.val)
    (fun i _ => hz (b i) rfl)).mp (Equiv.sum_comp e (fun i => i.val.val)).symm
  let i : I := ⟨s.1,Nat.zero_lt_of_lt s.2.isLt⟩
  have hb : b i = s := congrArg (Sigma.mk s.1) (Fin.ext hs.symm)
  exact (congrArg T hb).symm.trans (Fin.ext (he i (mem_univ _)).symm)

/-- For a weakly increasing shape of size `n` in `n` variables, a nonzero term of squarefree
content comes from a bijection between the cells outside the first column and the empty rows.
-/
private theorem exists_fill (ha : Monotone a) (hs : size a = n)
    {T : Box a → Fin n} (hn : coeff0 T ≠ 0) (hc : content T = mono 1) :
    ∃ e : NoninitialBox a ≃ EmptyRow a, fill e = T := by
  have hi : Function.Injective T := by
    intro s t h
    obtain ⟨u, hu⟩ := card_eq_one.mp (show #(univ.filter fun v => T v = T t) = 1 by
      rw [← content_apply, hc, mono_apply]; rfl)
    have hu' (v : Box a) (hv : T v = T t) : v = u :=
      mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ v,hv⟩)
    exact (hu' s h).trans (hu' t rfl).symm
  have hz (s : NoninitialBox a) : a (T s.val) = 0 := by
    by_contra h
    let t : Box a := ⟨T s.val,⟨0,Nat.pos_of_ne_zero h⟩⟩
    have he : T t = T s.val := first_column_eq_row ha hn t rfl
    exact s.prop (congrArg (fun v : Box a => v.2.val) (hi he).symm)
  let f : NoninitialBox a → EmptyRow a := fun s => ⟨T s.val, hz s⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)),card_rest hs⟩)
  refine ⟨e,funext fun s => ?_⟩
  unfold fill
  split_ifs with h
  · exact (first_column_eq_row ha hn s h).symm
  · rfl

/-- Let `a` be weakly increasing with `d` boxes in `d > 0` variables and `z` empty rows. Its
squarefree coefficient in `nonsymF a`, times the hooks outside the first column, is `z!` times
the full hook product. This is the count needed before symmetrization in Knop–Sahi Corollary
4.9, p. 10. -/
theorem squarefree_minimal {a : Fin (n+1) → ℕ} (ha : Monotone a) (hs : size a = n+1) :
    coeff (mono 1) (nonsymF a) * restHooks a =
      (Fintype.card (EmptyRow a)).factorial * hookProduct a := by
  rw [knop_sahi1996_thm_5_1_nonsymmetric, coeff_tableauF, sum_mul]
  have hinj : Function.Injective (fill (a := a)) := by
    intro e f h
    apply Equiv.ext
    intro s
    apply Subtype.ext
    simpa [fill, s.prop] using congrFun h s.val
  have hc : Fintype.card (NoninitialBox a ≃ EmptyRow a) =
      (Fintype.card (EmptyRow a)).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (card_rest hs)), card_rest hs]
  rw [← hc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  symm
  apply Fintype.sum_of_injective fill hinj
  · intro T ht
    split_ifs with h
    · rw [show coeff0 T = 0 from by_contra fun hn => ht (exists_fill ha hs hn h), zero_mul]
    · rw [zero_mul]
  · intro e
    have hi := fill_injective e
    have hb := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hi,show Fintype.card (Box a) = Fintype.card (Fin (n+1)) by
        simpa [Box, Fintype.card_sigma, size] using hs⟩
    have h : content (fill e) = mono 1 := by
      ext i
      rw [content_apply, mono_apply, Pi.one_apply, card_eq_one]
      obtain ⟨s,rfl⟩ := hb.2 i
      exact ⟨s,by ext t; simp [hi.eq_iff]⟩
    have hp : Proper (fill e) := by
      intro s t hatt he
      obtain rfl := hi he
      simp [Attacks] at hatt
    rw [if_pos h, coeff0, if_pos hp, restHooks, ← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    by_cases h0 : s.2.val = 0
    · simp [factor, leftLabel, h0, fill]
    · have hne : fill e s ≠ leftLabel (fill e) s := by
        rw [leftLabel, if_neg h0]
        intro he
        have hval := congrArg (fun v : Box a => v.2.val) (hi he)
        dsimp at hval
        omega
      simp [factor,h0,hne]

end SymFun.KnopSahi
