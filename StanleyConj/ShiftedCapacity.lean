import StanleyConj.ShiftedProbes
import StanleyConj.HoneycombTree

/-!
# Arm and leg bounds at a common addable site

The three column directions are independent modulo the union tangent.
Their dimension bounds the number of prescribed upper hooks. The
Lagrangian dimension identity gives the complementary bound upon
transposing the three diagrams.
-/

open Module YoungDiagram UnionCorr
open UnionCorr.StanleySmooth UnionCorr.StanleySmooth.Honeycomb
open UnionCorr.WGA UnionCorr.KTT
open scoped Classical

noncomputable section
namespace ShiftedJack.Incidence

variable {μ ν lam ρ : YoungDiagram} {T : Honeycomb.Triple} {t j a l : ℕ}

open SymFun StanleySum StanleySum.Aux StanleyDiagram Finset

/-- Row directions on the two inputs and column directions on the output. -/
def tests (T : Honeycomb.Triple) (t j a l : ℕ) :=
  prodSub (probe T.μ (row t) a l (T.μ.rowLen t - 1 - a))
    (prodSub (probe T.ν (row t) a l (T.ν.rowLen t - 1 - a))
      (probe T.lam (col j) a l j))

/-- The number of prescribed effective upper hooks of a given type. -/
def demand (T : Honeycomb.Triple) (t j a l : ℕ) :=
  (selected T.μ (row t) a l).card +
    ((selected T.ν (row t) a l).card + (selected T.lam (col j) a l).card)

/-- The three tests lie in the same ambient weight and contribute one
dimension per prescription, counting input and output separately. -/
theorem tests_facts (T : Honeycomb.Triple) (t j a l : ℕ) :
    tests T t j a l ≤ Ambient T a l ∧ finrank ℂ (tests T t j a l) = demand T t j a l := by
  have hm := probe_facts (Or.inl ⟨t,rfl⟩) (row_index (ρ := T.μ) (t := t) (a := a) (l := l))
  have hn := probe_facts (Or.inl ⟨t,rfl⟩) (row_index (ρ := T.ν) (t := t) (a := a) (l := l))
  have ho := probe_facts (ρ := T.lam) (a := a) (l := l) (k := j)
    (R := col j) (Or.inr ⟨j,rfl⟩) (fun _ h => (endpoints h).2.2)
  unfold tests Ambient demand
  rw [vT,wT,prodSub_inf_wtPiece,prodSub_inf_wtPiece,finrank_prodSub,finrank_prodSub,
    hm.2,hn.2,ho.2]
  exact ⟨fun _ h => ⟨hm.1 h.1,hn.1 h.2.1,ho.1 h.2.2⟩,rfl⟩

/-- At a common addable position no nonzero combination of the three
directions belongs to the union tangent. -/
theorem transverse (hc : T.One) (hm : Site T.μ t j 0) (hn : Site T.ν t j 0)
    (ho : Site T.lam t j 0) (a l : ℕ) :
    Disjoint (tests T t j a l) (Piece T a l) := by
  obtain ⟨h₁,h₂⟩ := Isospectral.diagrams_le_of_onUnion (lrCoeff_eq_one_size hc).symm
    (Horn.onUnion_of_one hc)
  rw [Piece,lowerPiece,span_tc_eq_tan hc]
  apply Submodule.disjoint_def.mpr
  intro v hv ht
  have x : comp1 v = 0 := input_zero (first _ _ _) h₁ hm.row ho.row ht.1 hv.1 hv.2.2
  have y : comp2 v = 0 := input_zero (second _ _ _) h₂ hn.row ho.row ht.1 hv.2.1 hv.2.2
  have z := output_zero (hm.col.trans ho.col.symm) ht.1 x hv.2.2
  funext i
  rcases i with i|i|i
  · exact congrFun x i
  · exact congrFun y i
  · exact congrFun z i

/-- The prescribed number plus the tangent dimension cannot exceed the
dimension of the three Hilbert scheme charts in this weight. -/
theorem bound (hc : T.One) (hm : Site T.μ t j 0) (hn : Site T.ν t j 0)
    (ho : Site T.lam t j 0) (a l : ℕ) :
    demand T t j a l + finrank ℂ (Piece T a l) ≤ finrank ℂ (Ambient T a l) := by
  obtain ⟨hle,he⟩ := tests_facts T t j a l
  have hp : Piece T a l ≤ Ambient T a l :=
    fun _ h => ⟨Submodule.span_le.mpr (fun _ hz => tcZero_le_vT hz) h.1,h.2⟩
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (tests T t j a l) (Piece T a l)
  rw [(transverse hc hm hn ho a l).eq_bot,finrank_bot,add_zero,he] at hh
  exact hh ▸ Submodule.finrank_mono (sup_le hle hp)

/-- The dimension of the ambient weight space counts all boxes of
that arm and leg. The other family of weights has first coordinate ≤ 0. -/
theorem ambient_total (T : Honeycomb.Triple) (a l : ℕ) :
    finrank ℂ (Ambient T a l) = armLegTotal T.μ T.ν T.lam (a,l) := by
  rw [Ambient,← count_vtWts,vtWts_eq_boxes,Multiset.count_add,
    Multiset.count_map,Multiset.count_map]
  have h (b : Box T.μ T.ν T.lam) : lowerWt a l ≠ -boxL b := by
    intro he
    have hx := congrArg (fun w : TBasis →₀ ℤ => w .e1) he
    simp only [lowerWt,boxL,wt2_neg,wt2_e1] at hx
    omega
  have e (b : Box T.μ T.ν T.lam) : lowerWt a l = boxU b ↔ boxAL b = (a,l) := by
    unfold boxU lowerWt
    constructor
    · intro he
      have hx := congrArg (fun w : TBasis →₀ ℤ => w .e1) he
      have hy := congrArg (fun w : TBasis →₀ ℤ => w .e2) he
      simp only [wt2_e1,wt2_e2] at hx hy
      exact Prod.ext (by omega) (by omega)
    · intro he
      rw [he]
  simp only [h,e,Multiset.filter_false,Multiset.card_zero,add_zero]
  rfl

/-- Transposition takes the complementary weight to the positive
first-coordinate weight for the transposed hook. -/
theorem swap_weight (q : ChartVar ρ.transpose)
    (h : chartWt ρ (Horn.swapVar ρ q) = wt2 1 1 - lowerWt a l) :
    chartWt ρ.transpose q = lowerWt l a := by
  obtain ⟨⟨d,b,c⟩,he⟩ := q
  have hx := congrArg (fun w : TBasis →₀ ℤ => w .e1) h
  have hy := congrArg (fun w : TBasis →₀ ℤ => w .e2) h
  ext i
  cases d <;> cases i <;>
    simp [Horn.swapVar,Horn.flipDir,Horn.swapCells,chartWt,dirWt,cellWt,lowerWt,wt2] at hx hy ⊢ <;>
    omega

/-- The complementary tangent weight injects into the lower piece of
the transposed triple. Together the two pieces account for at least
the whole ambient multiplicity by the Lagrangian identity. -/
theorem complementary (hc : T.One) (a l : ℕ) :
    finrank ℂ (Ambient T a l) ≤ finrank ℂ (Piece T a l) + finrank ℂ (Piece T.dual l a) := by
  let W := tangent T ⊓ wtPiece (wT T.μ T.ν T.lam) (wt2 1 1 - lowerWt a l)
  let f : W →ₗ[ℂ] Vectors T.dual :=
    { toFun := fun z => z.val ∘ Horn.swapTriple T.μ T.ν T.lam
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext i
    rcases i with i|i|i
    · obtain ⟨j,rfl⟩ := swapVar_surjective T.μ i
      exact congrFun h (.inl j)
    · obtain ⟨j,rfl⟩ := swapVar_surjective T.ν i
      exact congrFun h (.inr (.inl j))
    · obtain ⟨j,rfl⟩ := swapVar_surjective T.lam i
      exact congrFun h (.inr (.inr j))
  have hi : LinearMap.range f ≤ Piece T.dual l a := by
    rw [Piece,lowerPiece,span_tc_eq_tan hc.dual]
    rintro _ ⟨z,rfl⟩
    refine ⟨Horn.tangent_swap z.property.1,?_⟩
    intro i h
    apply z.property.2 (Horn.swapTriple T.μ T.ν T.lam i)
    intro he
    apply h
    rcases i with i|i|i
    · exact swap_weight (ρ := T.μ) (a := a) (l := l) i he
    · exact swap_weight (ρ := T.ν) (a := a) (l := l) i he
    · exact swap_weight (ρ := T.lam) (a := a) (l := l) i he
  have hle := Submodule.finrank_mono hi
  rw [LinearMap.finrank_range_of_inj hf] at hle
  have hs := Horn.smoothAtDim_of_one hc
  obtain ⟨U,hd,hw,hI,hU⟩ := exists_subspace_of_smoothAtDim hs
  have he := finrank_tc_piece (lrCoeff_eq_one_size hc).symm hs hd hw hU (lowerWt a l)
  rw [← SmoothLag.tanAt_zero_eq (LinCone.onUnion_of_smoothAtDim hs) U hI] at he
  rw [Ambient,← he,Piece,lowerPiece,span_tc_eq_tan hc]
  exact Nat.add_le_add_left hle _

/-- Transposing the site exchanges its two boundary lengths. -/
theorem dual_site (h : Site ρ t j 0) : Site ρ.transpose j t 0 :=
  ⟨h.small,by rw [rowLen_transpose,h.col],by rw [colLen_transpose,h.row]⟩

/-- Both demands fit the canonical arm and leg counts. The lower
demand is written on the conjugate triple with exchanged indices. -/
theorem capacities (hc : T.One) (hm : Site T.μ t j 0) (hn : Site T.ν t j 0)
    (ho : Site T.lam t j 0) (a l : ℕ) :
    demand T t j a l + finrank ℂ (Piece T a l) ≤ armLegTotal T.μ T.ν T.lam (a,l) ∧
      demand T.dual j t l a ≤ finrank ℂ (Piece T a l) := by
  refine ⟨(bound hc hm hn ho a l).trans_eq (ambient_total T a l),?_⟩
  have h := (bound hc.dual (dual_site hm) (dual_site hn) (dual_site ho) l a).trans
    (complementary hc.dual l a)
  rw [Honeycomb.Triple.dual_dual] at h
  exact Nat.le_of_add_le_add_right (h.trans_eq (Nat.add_comm _ _))

end ShiftedJack.Incidence
