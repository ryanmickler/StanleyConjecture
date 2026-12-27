import StanleyConj.HookRibbonInitialMinor

/-!
# Single-colour forbidden supports belong to the initial ideal

Codex, `bdd_circular_chains.md`, §2, Lemma 3, commit 52e4bc7. The two
rank bounds of (2) are handled on both lines. A chain in the sense of
`HookRibbonCircular` can be read as a strictly increasing diagonal.
Multiplication by a monomial then gives every larger exponent, including
all multiplicities on the given support.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p a b : ℕ} {t : Bool} {S : Finset (LSite p)}

/-- The actual coordinate of a line site in the selected orientation. -/
def lineCoord (pos : Bool) (e : LSite p) : NCoord p :=
  siteCoord (if pos then .inl e else .inr e)

/-- The support of an exponent restricted to a specified line. -/
def lineSupport (pos : Bool) (d : NCoord p →₀ ℕ) : Finset (LSite p) :=
  univ.filter fun e => lineCoord pos e ∈ d.support

/-- The squarefree product exponent of a set of sites on a line. -/
def lineExponent (pos : Bool) (S : Finset (LSite p)) : NCoord p →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single (lineCoord pos e) 1

/-- The two coordinate embeddings are injective separately. -/
theorem lineCoord_injective (pos : Bool) : Function.Injective (lineCoord (p := p) pos) := by
  intro i j h
  have he := siteEquiv.injective h
  cases pos <;> simpa using he

/-- The product of distinct variables on a line divides any monomial
whose support on that line contains them. -/
theorem lineExponent_le {pos : Bool} {d : NCoord p →₀ ℕ} (h : S ⊆ lineSupport pos d) :
    lineExponent pos S ≤ d := by
  intro c
  rw [lineExponent, Finsupp.finsetSum_apply]
  by_cases he : ∃ i ∈ S, lineCoord pos i = c
  · obtain ⟨i, hi, rfl⟩ := he
    rw [sum_eq_single i, Finsupp.single_eq_same]
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_filter.mp (h hi)).2)
    · exact fun j _ hj => Finsupp.single_eq_of_ne ((lineCoord_injective pos).ne hj.symm)
    · exact fun hn => (hn hi).elim
  · push Not at he
    rw [sum_eq_zero (fun i hi => Finsupp.single_eq_of_ne (he i hi).symm)]
    exact Nat.zero_le _

/-- Enumerate any chain by its sources. Distinct sources and the
chain condition make both lists strictly increasing. -/
theorem IsChain.enumerate (h : IsChain t S) :
    ∃ e : Fin S.card ≃ ↥S, StrictMono (fun i => (e i).val.src) ∧
      StrictMono (fun i => (e i).val.tgt) := by
  have hin : Function.Injective (fun i : ↥S => i.val.src) := by
    intro i j he
    exact Subtype.ext (h.2.1 _ i.property _ j.property he)
  let _ : LinearOrder ↥S := LinearOrder.lift' _ hin
  let e := Fintype.orderIsoFinOfCardEq (↥S) (Fintype.card_coe S)
  have hs : StrictMono (fun i => (e i).val.src) := fun _ _ hij => e.strictMono hij
  exact ⟨e.toEquiv, hs, fun i j hij =>
    h.2.2 _ (e i).property _ (e j).property (hs hij)⟩

/-- Each chain determines a full minor with the squarefree product
as leading monomial. The lists are retained for the rank test. -/
theorem IsChain.diagonal_lists (h : IsChain t S) (pos : Bool) :
    ∃ s r : Fin S.card → Fin p, StrictMono s ∧ StrictMono r ∧
      (∀ i, (s i).val + t.toNat ≤ (r i).val) ∧ entryExponent pos t s r = lineExponent pos S := by
  obtain ⟨e, hs, hr⟩ := h.enumerate
  refine ⟨_, _, hs, hr, ?_, ?_⟩
  · intro i
    rw [← h.1 _ (e i).property]
    exact (e i).val.property
  · unfold entryExponent lineExponent
    rw [← sum_attach S]
    refine Fintype.sum_equiv e _ (fun j => Finsupp.single (lineCoord pos j.val) (1 : ℕ)) fun i => ?_
    rw [← h.1 _ (e i).property, lineEntry_site]
    rfl

/-- **The rank part of Lemma 3.** A chain longer than the rank
on either line is the exact leading support of a monic polynomial
of the scheme fibre ideal. Each of its entries occurs once. -/
theorem IsChain.rank_initial_fibre {S : Finset (LSite (a+b+1))} (h : IsChain t S)
    (m : MonomialOrder.{0,0} (NCoord (a+b+1))) (pos : Bool)
    (hk : lineRank a b pos t < S.card) :
    ∃ f ∈ Pivot.fibreIdeal a b, (chainOrderWith m).Monic f ∧
      (chainOrderWith m).degree f = lineExponent pos S := by
  obtain ⟨s, r, hs, hr, hv, he⟩ := h.diagonal_lists pos
  have hd := rankMinor_diagonal m pos t hs hr hv
  exact ⟨rankMinor pos t s r, rankMinor_mem_fibre pos t s r hk, hd.2, hd.1.trans he⟩

/-- **The rank part of Lemma 3.** A chain longer than the rank
on either line is the exact leading support of a monic polynomial
of the reduced ideal. Each of its entries occurs once. -/
theorem IsChain.rank_initial {S : Finset (LSite (a+b+1))} (h : IsChain t S)
    (m : MonomialOrder.{0,0} (NCoord (a+b+1))) (pos : Bool)
    (hk : lineRank a b pos t < S.card) :
    ∃ f ∈ Zideal a b, (chainOrderWith m).Monic f ∧
      (chainOrderWith m).degree f = lineExponent pos S := by
  obtain ⟨f,hf,hm,he⟩ := h.rank_initial_fibre m pos hk
  exact ⟨f, pivotFibre_le_Zideal a b hf, hm, he⟩

/-- The leading exponents of an ideal are closed under divisibility
upwards, using the monomial of the exponent difference. -/
theorem exists_degree_of_le {σ : Type} (m : MonomialOrder.{0,0} σ)
    {I : Ideal (MvPolynomial σ ℂ)} {f : MvPolynomial σ ℂ} (hf : f ∈ I) (hne : f ≠ 0)
    {d : σ →₀ ℕ} (hd : m.degree f ≤ d) :
    ∃ g ∈ I, g ≠ 0 ∧ m.degree g = d := by
  classical
  have hm : (monomial (d - m.degree f) (1 : ℂ)) ≠ 0 := by simp
  refine ⟨_, I.mul_mem_left _ hf, mul_ne_zero hm hne, ?_⟩
  rw [m.degree_mul hm hne, m.degree_monomial]
  simp [tsub_add_cancel_of_le hd]

/-- Any support violating a single-colour bound lies in the initial
ideal, with arbitrary multiplicities. The conclusion uses the witness
form of `SquarefreeInitial` for the fixed order `chainOrder`. -/
theorem exists_degree_of_rank_violation_fibre {pos : Bool} {d : NCoord (a+b+1) →₀ ℕ}
    {S : Finset (LSite (a+b+1))} (hs : S ⊆ lineSupport pos d)
    (h : IsChain t S) (hk : lineRank a b pos t < S.card) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨f, hf, hm, he⟩ := h.rank_initial_fibre (KrullAux.someMonomialOrder _) pos hk
  exact exists_degree_of_le (chainOrder _) hf hm.ne_zero (he.le.trans (lineExponent_le hs))

/-- Any support violating a single-colour bound lies in the initial
ideal, with arbitrary multiplicities. The conclusion uses the witness
form of `SquarefreeInitial` for the fixed order `chainOrder`. -/
theorem exists_degree_of_rank_violation {pos : Bool} {d : NCoord (a+b+1) →₀ ℕ}
    {S : Finset (LSite (a+b+1))} (hs : S ⊆ lineSupport pos d)
    (h : IsChain t S) (hk : lineRank a b pos t < S.card) :
    ∃ f ∈ Zideal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨f,hf,hn,he⟩ := exists_degree_of_rank_violation_fibre hs h hk
  exact ⟨f, pivotFibre_le_Zideal a b hf, hn, he⟩

end SymFun.HookRibbon.Circular
