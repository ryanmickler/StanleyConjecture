import StanleyConj.HookRibbonInitialCount
import StanleyConj.HookRibbonShelling
import Mathlib.Data.Finsupp.Basic

/-!
# Indexing the parameter basis of a pure shelling

In a Boolean interval from `D i` to `F i`, remove the squarefree
monomial of `D i`. This identifies the remaining monomials with
arbitrary monomials in the numbered variables of the facet. The
degree cutoff includes the degree of the removed factor. In particular
a lower endpoint larger than the cutoff contributes no index.

We use the restriction sets and shelling criterion of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished
`mixed_hook_tours.md` at `6a9e64d`,
§3, via `existsUnique_of_mem_faces`. The count here works for any
finite site set and requires no circular grid.
-/

noncomputable section

namespace SymFun.HookRibbon.Shelling

open Finset Circular

variable {E : Type} {m d n : ℕ}

/-- The squarefree exponent vector of a set of sites. -/
def squarefreeExponent (S : Finset E) : E →₀ ℕ :=
  Finsupp.indicator S fun _ _ => 1

/-- A squarefree exponent is supported on precisely its defining set. -/
theorem support_squarefreeExponent (S : Finset E) : (squarefreeExponent S).support = S := by
  classical
  ext x
  simp [Finsupp.mem_support_iff,squarefreeExponent,Finsupp.indicator_apply]

/-- The degree of the squarefree factor is the size of the lower endpoint. -/
theorem degree_squarefreeExponent (S : Finset E) : (squarefreeExponent S).degree = S.card := by
  change (∑ x ∈ (squarefreeExponent S).support, squarefreeExponent S x) = _
  rw [support_squarefreeExponent]
  exact (sum_congr rfl (fun x hx => Finsupp.indicator_of_mem hx (fun _ _ => (1 : ℕ)))).trans
    (by simp)

/-- A monomial supported above `S` is divisible by its squarefree factor. -/
theorem squarefreeExponent_le {S : Finset E} {u : E →₀ ℕ} (h : S ⊆ u.support) :
    squarefreeExponent S ≤ u := by
  refine (Finsupp.le_iff _ _).mpr fun x hx => ?_
  rw [support_squarefreeExponent] at hx
  rw [squarefreeExponent,Finsupp.indicator_of_mem hx]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h hx))

/-- The site embedding specified by a numbering of the `d` elements
of a facet. -/
abbrev facetEmbedding {S : Finset E} (e : Fin d ≃ ↥S) : Fin d ↪ E :=
  ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective⟩

/-- Numbering a facet parametrizes precisely its sites. -/
theorem range_facetEmbedding {S : Finset E} (e : Fin d ≃ ↥S) :
    Set.range (facetEmbedding e) = (S : Set E) := by
  ext x
  exact ⟨by rintro ⟨j,rfl⟩; exact (e j).property,fun h =>
    ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩⟩

/-- A parameter exponent in the numbered variables gives an exponent
supported in the facet. -/
theorem facet_support {S : Finset E} (e : Fin d ≃ ↥S) (α : Fin d →₀ ℕ) :
    (α.mapDomain (facetEmbedding e)).support ⊆ S := by
  rw [Finsupp.support_mapDomain_embedding]
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  exact (e j).property

/-- Parameter exponents permitted with a fixed degree shift `r`.
The inequality is additive, so even the constant term is absent
when `r > n`. -/
def parameterBall (d r n : ℕ) : Finset (Fin d →₀ ℕ) :=
  (degreeBall (Fin d) n).filter fun α => α.degree + r ≤ n

/-- Membership in a shifted degree ball is exactly the shifted bound. -/
theorem mem_parameterBall {r : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ parameterBall d r n ↔ α.degree + r ≤ n := by
  rw [parameterBall,mem_filter,mem_degreeBall]
  omega

/-- Column indices are a facet index and a parameter exponent with
room for the squarefree lower endpoint. -/
abbrev ParameterColumn (D : Fin m → Finset E) (d n : ℕ) :=
  Σ i : Fin m, ↥(parameterBall d (D i).card n)

variable [Fintype E] [DecidableEq E] {F : Fin m → Finset E}

/-- The monomial indexed by a facet and an exponent in its numbered
coordinates, before making the change to linear parameters. -/
def columnExponent (F : Fin m → Finset E) (e : ∀ i, Fin d ≃ ↥(F i))
    (c : ParameterColumn (restriction F) d n) : E →₀ ℕ :=
  squarefreeExponent (restriction F c.1) + c.2.val.mapDomain (facetEmbedding (e c.1))

omit [Fintype E] in
/-- The indexed exponent lies in the required Boolean interval. -/
theorem columnExponent_interval (e : ∀ i, Fin d ≃ ↥(F i))
    (c : ParameterColumn (restriction F) d n) :
    restriction F c.1 ⊆ (columnExponent F e c).support ∧
      (columnExponent F e c).support ⊆ F c.1 := by
  rw [columnExponent,Finsupp.support_add_eq_union,support_squarefreeExponent]
  exact ⟨subset_union_left,union_subset (restriction_subset F _) (facet_support _ _)⟩

omit [Fintype E] in
/-- The degree of the indexed monomial includes the restriction set. -/
theorem columnExponent_degree (e : ∀ i, Fin d ≃ ↥(F i))
    (c : ParameterColumn (restriction F) d n) :
    (columnExponent F e c).degree ≤ n := by
  rw [columnExponent,map_add,degree_squarefreeExponent,Finsupp.degree_mapDomain,add_comm]
  exact mem_parameterBall.mp c.2.property

omit [Fintype E] in
/-- Uniqueness of the shelling interval determines the facet index.
Cancellation and the numbering then determine the remaining exponent. -/
theorem columnExponent_injective (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i)) :
    Function.Injective (columnExponent (n := n) F e) := by
  rintro ⟨i,α⟩ ⟨j,β⟩ he
  have left := columnExponent_interval (n := n) e ⟨i,α⟩
  have right := columnExponent_interval (n := n) e ⟨j,β⟩
  rw [← he] at right
  have eq : i = j := (existsUnique_of_mem_faces hs
    (mem_faces.mpr ⟨i,left.2⟩)).unique left right
  subst j
  have same : α = β := Subtype.ext
    (Finsupp.mapDomain_injective (facetEmbedding (e i)).injective (add_left_cancel he))
  rw [same]

/-- The row corresponding to a column in numbered facet coordinates. -/
def columnRow (F : Fin m → Finset E) (e : ∀ i, Fin d ≃ ↥(F i))
    (c : ParameterColumn (restriction F) d n) : ↥(faceBall (faces F) n) :=
  ⟨columnExponent F e c,mem_filter.mpr ⟨mem_degreeBall.mpr (columnExponent_degree e c),
    mem_faces.mpr ⟨c.1,(columnExponent_interval e c).2⟩⟩⟩

/-- Factoring out the restriction monomial from the unique interval
containing the support of a face monomial recovers its column. -/
theorem columnRow_bijective (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i)) :
    Function.Bijective (columnRow (n := n) F e) := by
  refine ⟨fun _ _ h => columnExponent_injective hs e (congrArg Subtype.val h),?_⟩
  rintro ⟨u,hu⟩
  obtain ⟨deg,face⟩ := mem_filter.mp hu
  obtain ⟨i,lo,hi⟩ := (existsUnique_of_mem_faces hs face).exists
  let v := u - squarefreeExponent (restriction F i)
  have sum : squarefreeExponent (restriction F i) + v = u :=
    add_tsub_cancel_of_le (squarefreeExponent_le lo)
  have sub : (v.support : Set E) ⊆ Set.range (facetEmbedding (e i)) := by
    rw [range_facetEmbedding]
    exact Finset.coe_subset.mpr (Finsupp.support_tsub.trans hi)
  let α := v.comapDomain (facetEmbedding (e i)) (facetEmbedding (e i)).injective.injOn
  have eq : α.mapDomain (facetEmbedding (e i)) = v :=
    Finsupp.mapDomain_comapDomain _ (facetEmbedding (e i)).injective v sub
  have mem : α ∈ parameterBall d (restriction F i).card n := by
    rw [mem_parameterBall,← Finsupp.degree_mapDomain (facetEmbedding (e i)) α,eq,add_comm,
      ← degree_squarefreeExponent,← map_add,sum]
    exact mem_degreeBall.mp deg
  refine ⟨⟨i,α,mem⟩,Subtype.ext ?_⟩
  change squarefreeExponent (restriction F i) + α.mapDomain (facetEmbedding (e i)) = u
  rw [eq,sum]

end SymFun.HookRibbon.Shelling
