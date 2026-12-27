import StanleyConj.HookRibbonTopPlanes

/-!
# A common coordinate plane of largest dimension forces containment

Let `I` and `J` be polynomial ideals, with `J` prime. Assume every
standard monomial for their intersection uses at most `d` variables.
If both initial schemes contain the same coordinate plane of positive
dimension `d`, then `I ≤ J`.

If `g ∈ I` is outside `J`, multiplication by `g` embeds a shifted copy
of the quotient by `J` into the kernel of the projection from the
quotient by the intersection onto the quotient by `I`. This counts
the shared plane twice. The support bound permits only one copy up
to an error of smaller order. All comparisons use finite degree
cutoffs, so neither ideal needs to be homogeneous.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial Module
open scoped MonomialOrder

variable {E K : Type} [Field K] [DecidableEq E]
variable [Fintype E] {m : MonomialOrder.{0,0} E} {I J : Ideal (MvPolynomial E K)}

omit [DecidableEq E] in
/-- No nonzero linear combination of standard monomials lies in the
ideal. This form allows the ideal to change after a projection. -/
private theorem standard_coefficients_zero (m : MonomialOrder.{0,0} E)
    (I : Ideal (MvPolynomial E K)) (n : ℕ)
    (c : standardBall m (I.restrictScalars K) n → K)
    (h : (∑ i, c i • monomial i.val (1 : K)) ∈ I) : ∀ i, c i = 0 := by
  change _ ∈ I.restrictScalars K at h
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply] at h
  apply Fintype.linearIndependent_iff.mp
    (standardBall_linearIndependent m (I.restrictScalars K) n)
  simpa only [map_sum, map_smul] using h

omit [DecidableEq E] in
/-- A separating polynomial gives two independent lists in the
quotient by the intersection, with a shift by its total degree for
the list from the prime ideal. -/
theorem DegreeFirst.filteredHilbert_inf_lower (hm : DegreeFirst m) (hJ : J.IsPrime)
    {g : MvPolynomial E K} (hi : g ∈ I) (hj : g ∉ J) {n : ℕ} (hn : g.totalDegree ≤ n) :
    filteredHilbert (I.restrictScalars K) n +
      filteredHilbert (J.restrictScalars K) (n-g.totalDegree) ≤
      filteredHilbert ((I ⊓ J).restrictScalars K) n := by
  classical
  let V := (I ⊓ J).restrictScalars K
  let X := standardBall m (I.restrictScalars K) n
  let Y := standardBall m (J.restrictScalars K) (n-g.totalDegree)
  let A (i : X) := monomial i.val (1 : K)
  let B (j : Y) := monomial j.val (1 : K)
  let u : (↥X ⊕ ↥Y) → MvPolynomial E K := Sum.elim A (fun j => g * B j)
  have hlin : LinearIndependent K (fun z => V.mkQ (u z)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let a := ∑ i : X, c (.inl i) • A i
    let b := ∑ j : Y, c (.inr j) • B j
    have hab : a + g * b ∈ V := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simpa only [Fintype.sum_sum_type, u, Sum.elim_inl, Sum.elim_inr, a, b,
        Finset.mul_sum, mul_smul_comm, map_add, map_sum, map_smul] using hc
    change a + g * b ∈ I ⊓ J at hab
    have ha : a ∈ I := by
      simpa only [add_sub_cancel_right] using I.sub_mem hab.1 (I.mul_mem_right b hi)
    have ca := standard_coefficients_zero m I n (fun i => c (.inl i)) ha
    have ha0 : a = 0 := sum_eq_zero fun i _ => by rw [ca i, zero_smul]
    have hjb := hab.2
    rw [ha0, zero_add] at hjb
    have hb := (hJ.mem_or_mem hjb).resolve_left hj
    have cb := standard_coefficients_zero m J (n-g.totalDegree) (fun j => c (.inr j)) hb
    exact Sum.rec ca cb
  have hspan : Submodule.span K (Set.range (fun z => V.mkQ (u z))) ≤
      (restrictTotalDegree E K n).map V.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    refine ⟨u z, ?_, rfl⟩
    change u z ∈ restrictTotalDegree E K n
    rw [mem_restrictTotalDegree]
    cases z with
    | inl i =>
      change (monomial i.val (1 : K)).totalDegree ≤ n
      rw [totalDegree_monomial _ one_ne_zero]
      exact (mem_standardBall.mp i.property).1
    | inr j =>
      change (g * monomial j.val (1 : K)).totalDegree ≤ n
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_monomial _ one_ne_zero]
      change g.totalDegree + j.val.degree ≤ n
      have := (mem_standardBall.mp j.property).1
      omega
  have h := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hlin, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at h
  rw [hm.filteredHilbert_eq (I.restrictScalars K), hm.filteredHilbert_eq (J.restrictScalars K)]
  exact h

/-- Suppose all standard monomials of the intersection use at most
`r+1` variables. A common plane of that dimension forces every
equation of `I` to vanish on the prime component defined by `J`. -/
theorem DegreeFirst.le_of_shared_standardPlane (hm : DegreeFirst m) (hJ : J.IsPrime)
    {r : ℕ} (h : SupportBound m (I ⊓ J) (r+1))
    {S : Finset E} (hS : S.card = r+1) (hi : StandardPlane m I S)
    (hj : StandardPlane m J S) : I ≤ J := by
  classical
  intro g hg
  by_contra hgj
  let f := (standardPlanes m (I ⊓ J) (r+1)).card
  have hcount : f + 1 ≤ (standardPlanes m I (r+1)).card + (standardPlanes m J (r+1)).card := by
    have hpos : 0 < (standardPlanes m I (r+1) ∩ standardPlanes m J (r+1)).card := card_pos.mpr
      ⟨S, mem_inter.mpr ⟨mem_standardPlanes.mpr ⟨hS,hi⟩, mem_standardPlanes.mpr ⟨hS,hj⟩⟩⟩
    unfold f
    rw [standardPlanes_inf, ← card_union_add_card_inter]
    exact Nat.add_le_add_left hpos _
  obtain ⟨C,hC⟩ := hm.planes_upper h
  let k := g.totalDegree
  let c := C + (f+1)*k
  let n := 2*r + k + c*(r+1) + 1
  have hn : k ≤ n := by unfold n; omega
  have hb : (f+1) * (n-k).choose (r+1) ≤
      filteredHilbert ((I ⊓ J).restrictScalars K) n := by
    apply le_trans (Nat.mul_le_mul_right _ hcount)
    rw [add_mul]
    apply le_trans _ (hm.filteredHilbert_inf_lower hJ hg hgj hn)
    apply Nat.add_le_add _ (hm.planes_lower J _ _)
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le n k))).trans
      (hm.planes_lower I _ n)
  have hu : (f+1) * (n-k).choose (r+1) ≤ f * n.choose (r+1) + C * n.choose r :=
    hb.trans (hC n (by unfold n; omega))
  have hshift := Nat.mul_le_mul_left (f+1) (choose_shift_bound n k r)
  rw [mul_add, ← mul_assoc, Nat.succ_mul f] at hshift
  have hlt := choose_dominates (n := n) (r := r) (c := c) (by unfold n; omega)
  unfold c at hlt
  rw [add_mul] at hlt
  omega

end SymFun.HookRibbon.Circular
