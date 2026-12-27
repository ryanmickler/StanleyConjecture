import StanleyConj.HookRibbonPrefixSignaturePair
import StanleyConj.HookRibbonInitialFiltered
import StanleyConj.HookRibbonGerm

/-!
# Prefix exponents through each degree

For the convention of `StanleyConj/HookRibbonInitialPrefixHeight.lean`, row i
and column j represent A i j and B j i. The interface `Presents` avoids
importing the separate prefix initial-ideal branch. It asks only that
membership in the supplied family be given by the prefix tests. We count its
exponents by the signed chains of `prefix_count.md` §§2–3 at `6ea539c` and
reduce the filtered Hilbert lower bound to independence.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Geo Finset MvPolynomial

variable {n a b N : ℕ}

/-- Read the two arrays in common row and column order. -/
def arrays (d : NCoord n →₀ ℕ) : Square n × Square n :=
  (fun i j => d (.A i j),fun i j => d (.B j i))

/-- Two arrays recover exactly one exponent on the matrix variables. -/
def arrayEquiv (n : ℕ) : (NCoord n →₀ ℕ) ≃ Square n × Square n where
  toFun := arrays
  invFun z := Finsupp.equivFunOnFinite.symm fun
    | .A i j => z.1 i j
    | .B j i => z.2 i j
  left_inv d := by
    ext c
    cases c <;> rfl
  right_inv z := rfl

/-- The two disjoint squares index the coordinates. -/
def coords (n : ℕ) : (Fin n × Fin n) ⊕ (Fin n × Fin n) ≃ NCoord n where
  toFun
    | .inl (i,j) => .A i j
    | .inr (i,j) => .B j i
  invFun
    | .A i j => .inl (i,j)
    | .B j i => .inr (i,j)
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl

/-- Total mass as a sum over the finite matrix indices. -/
theorem mass_eq_sum (A : Square n) : mass A n n = ∑ i, ∑ j, A i j := by
  rw [mass,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  simp [entry]

/-- Exponent degree is the sum of the two square masses. -/
theorem degree_arrays (d : NCoord n →₀ ℕ) :
    d.degree = mass (arrays d).1 n n + mass (arrays d).2 n n := by
  rw [Finsupp.degree_eq_sum,mass_eq_sum,mass_eq_sum,
    ← Equiv.sum_comp (coords n) (fun c => d c),Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

/-- The face family uses the two ranks and both prefix inequalities
of (2) of the heights note, applied to the support of each exponent. -/
def Presents (a b : ℕ) (Δ : Finset (Finset (NCoord (a+b+1)))) : Prop :=
  ∀ d : NCoord (a+b+1) →₀ ℕ, d.support ∈ Δ ↔ Prefix a b (arrays d).1 (arrays d).2

variable {Δ : Finset (Finset (NCoord (a+b+1)))}

/-- A maximum specified by the finite strict-chain test agrees with
the recurrence height whenever the two chain predicates agree. -/
theorem height_eq_max {A : Square n} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (C : ℕ → Prop) [DecidablePred C] (e : ∀ k, C k ↔ StrictChain A i j k) :
    height A i j = Nat.findGreatest C n := by
  have hk := (tab_length A i j).le_of_fits (tab_fits A i j).1
  apply le_antisymm
  · exact Nat.le_findGreatest (hk.trans hi) ((e _).mpr ((strictChain_iff A hi hj _).mpr le_rfl))
  · apply (strictChain_iff A hi hj _).mp
    exact (e _).mp (Nat.findGreatest_spec (Nat.zero_le n) ((e 0).mpr (strictChain_zero _ _ _)))

/-- The support test can use either the classical or the finite
decision procedure in the definition of the maximum. -/
theorem max_dec (C : ℕ → Prop) (p : ℕ) (d e : DecidablePred C) :
    @Nat.findGreatest C d p = @Nat.findGreatest C e p := by rw [Subsingleton.elim d e]

open Classical in
/-- Transfer the height definition of `HookRibbonInitialPrefixHeight` with no
dependency on its other initial-ideal files. For `H := squareHeight`, both height
formulas agree by `max_dec` after unfolding. The first switches source and target
indices, and the second reads B transposed. -/
theorem presents_of_tests (H : Bool → Finset (NCoord (a+b+1)) → ℕ → ℕ → ℕ)
    (tests : ∀ S, S ∈ Δ ↔
      let p := a+b+1
      H false S p p ≤ a ∧ H true S p p ≤ b ∧
        (∀ k, 0 < k → k < p → H false S k p + H true S k p ≤ k) ∧
        (∀ k, 0 < k → k < p → H false S p k + H true S p k ≤ k))
    (hu : ∀ S i j, H false S i j = Nat.findGreatest (fun k =>
      ∃ s r : Fin k → Fin (a+b+1), StrictMono s ∧ StrictMono r ∧
        (∀ z, (s z).val < j) ∧ (∀ z, (r z).val < i) ∧
        ∀ z, NCoord.A (r z) (s z) ∈ S) (a+b+1))
    (hv : ∀ S i j, H true S i j = Nat.findGreatest (fun k =>
      ∃ s r : Fin k → Fin (a+b+1), StrictMono s ∧ StrictMono r ∧
        (∀ z, (s z).val < i) ∧ (∀ z, (r z).val < j) ∧
        ∀ z, NCoord.B (r z) (s z) ∈ S) (a+b+1)) : Presents a b Δ := by
  intro d
  have u {i j : ℕ} (hi : i ≤ a+b+1) (hj : j ≤ a+b+1) :
      height (arrays d).1 i j = H false d.support i j := by
    rw [hu]
    apply height_eq_max hi hj
    intro k
    constructor
    · rintro ⟨s,r,hs,hr,cs,cr,h⟩
      exact ⟨r,s,hr,hs,cr,cs,fun z => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h z))⟩
    · rintro ⟨r,s,hr,hs,cr,cs,h⟩
      exact ⟨s,r,hs,hr,cs,cr,fun z => Finsupp.mem_support_iff.mpr (h z).ne'⟩
  have v {i j : ℕ} (hi : i ≤ a+b+1) (hj : j ≤ a+b+1) :
      height (arrays d).2 i j = H true d.support i j := by
    rw [hv]
    apply height_eq_max hi hj
    intro k
    constructor
    · rintro ⟨s,r,hs,hr,cs,cr,h⟩
      exact ⟨s,r,hs,hr,cs,cr,fun z => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h z))⟩
    · rintro ⟨s,r,hs,hr,cs,cr,h⟩
      exact ⟨s,r,hs,hr,cs,cr,fun z => Finsupp.mem_support_iff.mpr (h z).ne'⟩
  rw [tests]
  constructor
  · rintro ⟨f,g,x,y⟩
    exact ⟨(u le_rfl le_rfl).trans_le f,(v le_rfl le_rfl).trans_le g,
      fun k hk l => by rw [u l.le le_rfl,v l.le le_rfl]; exact x k hk l,
      fun k hk l => by rw [u le_rfl l.le,v le_rfl l.le]; exact y k hk l⟩
  · intro h
    exact ⟨(u le_rfl le_rfl).symm.trans_le h.first,(v le_rfl le_rfl).symm.trans_le h.second,
      fun k hk l => by rw [← u l.le le_rfl,← v l.le le_rfl]; exact h.rows k hk l,
      fun k hk l => by rw [← u le_rfl l.le,← v le_rfl l.le]; exact h.cols k hk l⟩

/-- All exponents on the given prefix faces correspond to signature pairs. -/
def exponentEquiv (h : Presents a b Δ) :
    {d : NCoord (a+b+1) →₀ ℕ // d.support ∈ Δ} ≃ Signatures a b :=
  (Equiv.subtypeEquiv (p := fun d : NCoord (a+b+1) →₀ ℕ => d.support ∈ Δ)
    (q := fun z : Square (a+b+1) × Square (a+b+1) => Prefix a b z.1 z.2) (arrayEquiv (a+b+1)) h).trans (prefixEquiv a b)

/-- The unsigned top degree equals the ordinary exponent degree. -/
theorem exponentEquiv_degree (h : Presents a b Δ)
    (d : {d : NCoord (a+b+1) →₀ ℕ // d.support ∈ Δ}) :
    (exponentEquiv h d).degree = d.val.degree :=
  (prefixEquiv_degree (a := a) (b := b) ⟨arrays d.val,(h d.val).mp d.property⟩).trans
    (degree_arrays d.val).symm

/-- Chains with ordinary degree through N. -/
abbrev Bounded (a b N : ℕ) := {w : Signatures a b // w.degree ≤ N}

/-- Restrict the bijection to the actual filtered monomial ball. -/
def ballEquiv (h : Presents a b Δ) (N : ℕ) : ↥(faceBall Δ N) ≃ Bounded a b N := by
  let e : ↥(faceBall Δ N) ≃
      {d : {d : NCoord (a+b+1) →₀ ℕ // d.support ∈ Δ} // d.val.degree ≤ N} :=
    { toFun := fun d => ⟨⟨d.val,(mem_filter.mp d.property).2⟩,
        mem_degreeBall.mp (mem_filter.mp d.property).1⟩
      invFun := fun d => ⟨d.val.val,mem_filter.mpr
        ⟨mem_degreeBall.mpr d.property,d.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (Equiv.subtypeEquiv (exponentEquiv h) fun d => by
    rw [exponentEquiv_degree])

/-- The cumulative binomial transform counts the integral signature pairs
of bounded degree. No independence or Hilbert hypothesis enters this count. -/
theorem signature_count (h : Presents a b Δ) (N : ℕ) :
    (∑ S ∈ Δ, N.choose S.card) = Nat.card (Bounded a b N) := by
  rw [← card_faceBall,← Nat.card_congr (ballEquiv h N),Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The remaining algebraic lower test of §3. Assign a polynomial to
each signature pair, through its own ordinary degree, with classes
linearly independent in the quotient by the reduced circular ideal. -/
def IndependentRepresentatives (a b : ℕ) : Prop :=
  ∃ P : Signatures a b → MvPolynomial (NCoord (a+b+1)) ℂ,
    (∀ w, (P w).totalDegree ≤ w.degree) ∧
    LinearIndependent ℂ (fun w => ((Zideal a b).restrictScalars ℂ).mkQ (P w))

/-- Independent representatives indexed by the signed chains imply the
missing lower inequality for the reduced Hilbert function, at all cutoffs. -/
theorem count_le_filteredHilbert (h : Presents a b Δ) (ind : IndependentRepresentatives a b)
    (N : ℕ) : (∑ S ∈ Δ, N.choose S.card) ≤
    filteredHilbert ((Zideal a b).restrictScalars ℂ) N := by
  classical
  obtain ⟨P,deg,li⟩ := ind
  let f : ↥(faceBall Δ N) → Signatures a b := fun d => (ballEquiv h N d).val
  have inj : Function.Injective f := Subtype.val_injective.comp (ballEquiv h N).injective
  have l := li.comp f inj
  rw [← card_faceBall,← Fintype.card_coe,← finrank_span_eq_card l,filteredHilbert]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨d,rfl⟩
  exact ⟨P (f d),(mem_restrictTotalDegree _ _ _).mpr
    ((deg (f d)).trans (ballEquiv h N d).property),rfl⟩

end SymFun.HookRibbon.Circular.PrefixSignature
