import StanleyConj.HookRibbonPrefixSignatureComplement

/-!
# Leading exponents of the selected terms

Combine the two independent flag calculations in §3 of
`prefix_count.md` at `6ea539c`. The common enumeration used in
Cauchy–Binet may differ from the local order on the preferred subset.
Its permutation changes no leading exponents.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial Matrix

variable {n l a b : ℕ}

/-- The Cauchy–Binet enumeration of the preferred subset is the
local list up to permutation. -/
theorem best_perm (t : Bool) (h : l ≤ n) :
    ∃ σ : Equiv.Perm (Fin l), minorIndex (best t h) = pick t h ∘ σ := by
  let D := best t h
  let e : Fin l ≃ ↥D.val := (equivFinOfCardEq (mem_powersetCard.mp D.property).2).symm
  have hv (i : Fin l) : ∃ j, pick t h j = minorIndex D i := by
    obtain ⟨j,_,he⟩ := mem_image.mp (show minorIndex D i ∈ univ.image (pick t h) from
      (e i).property)
    exact ⟨j,he⟩
  choose f hf using hv
  have inj : Function.Injective f := by
    intro i j eq
    apply e.injective
    apply Subtype.ext
    change minorIndex D i = minorIndex D j
    rw [← hf,← hf,eq]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),
    funext fun i => (hf i).symm⟩

/-- The diagonal part of the preferred term is a nonzero monomial
with the selected diagonal variables, each once. -/
theorem middle_leading (m : MonomialOrder.{0,0} (Param (a+b+1))) (t : Bool)
    (h : l ≤ a+b+1) (hr : l ≤ if t then b else a) :
    let p := ∏ i, middle a b t (minorIndex (best t h) i)
    p ≠ 0 ∧ m.degree p = chosen t h := by
  obtain ⟨σ,eq⟩ := best_perm t h
  have step (i : Fin l) : middle a b t (pick t h i) = diagVars _ (pick t h i) := by
    have lt := allowed_best t h hr (pick t h i) (mem_image_of_mem _ (mem_univ i))
    exact ite_eq_left lt
  have changeOrder : (∏ i, middle a b t (minorIndex (best t h) i)) =
      ∏ i, diagVars (a+b+1) (pick t h i) := by
    rw [eq]
    simp only [Function.comp_apply,step]
    exact Equiv.prod_comp σ (fun i => diagVars (a+b+1) (pick t h i))
  dsimp only
  rw [changeOrder]
  have nz (i : Fin l) (_ : i ∈ univ) : diagVars (a+b+1) (pick t h i) ≠ 0 := X_ne_zero _
  refine ⟨prod_ne_zero_iff.mpr nz,?_⟩
  rw [m.degree_prod nz]
  simp only [diagVars,MonomialOrder.degree_X,chosen,pick,index]

/-- The exponent for the chosen flag factor on either side of a minor. -/
def flagPower (l : ℕ) (t s : Bool) (S : Finset (Fin n)) :=
  flag s (if t then Sᶜ else S) + (if t then l-1 else 0) • flag s (univ : Finset (Fin n))

/-- The preferred flag factor has the stated degree in the local ordering. -/
theorem pick_leading (blockId : BlockIdentity (Param n))
    {m : MonomialOrder.{0,0} (Param n)} (hm : PrefersFlags n m) (t s : Bool)
    (S : Finset (Fin n)) (hs : S.card = l) (hl : 0 < l) (h : l ≤ n) :
    let f := ((factor n t s).submatrix (S.orderEmbOfFin hs) (pick t h)).det
    f ≠ 0 ∧ m.degree f = flagPower l t s S := by
  cases t
  · have eq : pick false h = Fin.castLE h := rfl
    simpa [flagPower,flagDet,factor,eq] using flag_leading hm s S hs h
  · exact adjugate_leading blockId hm s S hs hl h

/-- The arbitrary enumeration of the Cauchy–Binet term gives exactly
the same leading exponent on each flag factor. -/
theorem factor_leading (blockId : BlockIdentity (Param n))
    {m : MonomialOrder.{0,0} (Param n)} (hm : PrefersFlags n m) (t s : Bool)
    (S : Finset (Fin n)) (hs : S.card = l) (hl : 0 < l) (h : l ≤ n) :
    let f := ((factor n t s).submatrix (S.orderEmbOfFin hs) (minorIndex (best t h))).det
    f ≠ 0 ∧ m.degree f = flagPower l t s S := by
  obtain ⟨σ,eq⟩ := best_perm t h
  obtain ⟨nz,lead⟩ := pick_leading blockId hm t s S hs hl h
  have aux := reorder_degree m ((factor n t s).submatrix (S.orderEmbOfFin hs) (pick t h))
    (Equiv.refl _) σ nz
  dsimp only
  rw [eq]
  exact ⟨aux.1,aux.2.trans lead⟩

/-- Multiplying the two flags and the selected variables gives
the explicit predicted exponent. -/
theorem best_leading (blockId : BlockIdentity (Param (a+b+1)))
    {m : MonomialOrder.{0,0} (Param (a+b+1))} (hm : PrefersFlags (a+b+1) m)
    (t : Bool) (hl : 0 < l) (h : l ≤ a+b+1) (hr : l ≤ if t then b else a)
    (S T : Finset (Fin (a+b+1))) (hs : S.card = l) (ht : T.card = l) :
    let f := summand (a := a) (b := b) t (S.orderEmbOfFin hs) (T.orderEmbOfFin ht) (best t h)
    f ≠ 0 ∧ m.degree f = expected t h S T := by
  obtain ⟨dn,dd⟩ := middle_leading m t h hr
  obtain ⟨sn,sd⟩ := factor_leading blockId hm t false S hs hl h
  obtain ⟨tn,td⟩ := factor_leading blockId hm t true T ht hl h
  refine ⟨mul_ne_zero (mul_ne_zero dn sn) tn,?_⟩
  refine (m.degree_mul (mul_ne_zero dn sn) tn).trans ?_
  rw [m.degree_mul dn sn,dd,sd,td,expected,flagPower,flagPower,smul_add]
  ac_rfl

/-- A simultaneous leading-exponent theorem from two order properties
and the complementary block identity over the parameter ring. -/
theorem expectedLeading_of_order (blockId : BlockIdentity (Param (a+b+1)))
    {m : MonomialOrder.{0,0} (Param (a+b+1))}
    (hp : PrefersScore a b m) (hf : PrefersFlags (a+b+1) m) :
    ExpectedLeading a b m := by
  intro t l hl hr S T hs ht
  have h : l ≤ a+b+1 := by split at hr <;> omega
  obtain ⟨nz,d⟩ := best_leading blockId hf t hl h hr S T hs ht
  obtain ⟨p,e⟩ := degree_best hp t h hr (S.orderEmbOfFin hs) (T.orderEmbOfFin ht) nz
  exact ⟨p,e.trans d⟩

end SymFun.HookRibbon.Circular.PrefixSignature
