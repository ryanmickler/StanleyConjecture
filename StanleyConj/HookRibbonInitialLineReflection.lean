import StanleyConj.HookRibbonInitialEndpointFamily

/-!
# Reflection of the diagonal comparison

Codex, `bdd_circular_facets.md` §§1, 4–5 at 52e4bc7 (unpublished). The
rank bounds have already been exchanged when choosing the second
support. Reflection preserves the local one-based product and identifies
the two diagonal tests exactly.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p : ℕ} {E : Type} {w : E → ℕ} {Y Z : Set (E → ℂ)}

/-- Weight-preserving injective relabelling preserves each monomial cost. -/
theorem weight_relabel {e : E → E} (hw : ∀ i, w (e i) = w i) (d : E →₀ ℕ) :
    Finsupp.weight w (d.mapDomain e) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add,map_add,ha,hb,map_add]
  | single i r => rw [Finsupp.mapDomain_single,Finsupp.weight_single,Finsupp.weight_single,hw]

/-- Extracting a weight piece commutes with renaming the variables
by a weight-preserving injection. -/
theorem weightPiece_rename {e : E → E} (he : Function.Injective e)
    (hw : ∀ i, w (e i) = w i) (n : ℕ) (f : MvPolynomial E ℂ) :
    weightPiece w n (rename e f) = rename e (weightPiece w n f) := by
  classical
  rw [weightPiece,weightPiece,support_rename_of_injective he,sum_filter,sum_filter,
    sum_image (Finsupp.mapDomain_injective he).injOn,map_sum]
  apply sum_congr rfl
  intro d _
  rw [weight_relabel hw,coeff_rename_mapDomain e he]
  split <;> simp [rename_monomial]

/-- A change of variables respecting the weights also acts on the limit. -/
theorem weightLimit_relabel {e : E → E} (he : Function.Injective e)
    (hw : ∀ i, w (e i) = w i) (h : ∀ x ∈ Y, x ∘ e ∈ Z)
    {v : E → ℂ} (hv : v ∈ weightLimit w Y) : v ∘ e ∈ weightLimit w Z := by
  classical
  intro f hf n hn
  have hr : rename e f ∈ vanishingIdeal ℂ Y := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [aeval_eq_eval,eval_rename]
    exact mem_vanishingIdeal_iff.mp hf _ (h _ hx)
  rw [← eval_rename,← weightPiece_rename he hw]
  apply hv _ hr
  rw [support_rename_of_injective he]
  rintro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  rw [weight_relabel hw]
  exact hn a ha

/-- Exchange the copies of the same site. In physical indexing this
reverses both indices and exchanges the block colours. -/
def flipLine (c : NCoord p) : NCoord p := siteCoord (coordSite c).swap

/-- Site indexing commutes with reflection. -/
theorem coordSite_flipLine (c : NCoord p) : coordSite (flipLine c) = (coordSite c).swap :=
  siteEquiv.left_inv _

/-- The exchange is an involution in every size. -/
theorem flipLine_involutive : Function.Involutive (flipLine (p := p)) := by
  intro c
  rw [flipLine,coordSite_flipLine,Sum.swap_swap]
  exact siteEquiv.right_inv c

/-- Reflection preserves the diagonal weight. -/
theorem diagonalCost_flipLine (c : NCoord p) : diagonalCost (flipLine c) = diagonalCost c := by
  have he : lineArrow (flipLine c) = lineArrow c := by
    simp only [lineArrow,coordSite_flipLine]
    cases coordSite c <;> rfl
  rw [diagonalCost,indexProduct,he]
  rfl

/-- Reflection sends the explicit endpoint family to the other line. -/
theorem endpointFamily_flip {pos : Bool} {S : Finset (LSite p)} {x : NCoord p → ℂ}
    (hx : x ∈ endpointFamily pos S) : x ∘ flipLine ∈ endpointFamily (!pos) S := by
  obtain ⟨H,A,ha,rfl⟩ := hx
  refine ⟨H,A,ha,?_⟩
  funext c
  simp only [Function.comp_apply,readLine,lineArrow,coordSite_flipLine]
  cases coordSite c <;> cases pos <;> rfl

/-- Reflection takes the coordinate plane to the opposite plane. -/
theorem sitePlane_flip {pos : Bool} {S : Finset (LSite p)} {x : NCoord p → ℂ}
    (hx : x ∈ sitePlane pos S) : x ∘ flipLine ∈ sitePlane (!pos) S := by
  intro c hc
  apply hx
  intro hm
  obtain ⟨s,hs,he⟩ := mem_image.mp hm
  apply hc
  refine mem_image.mpr ⟨s,hs,?_⟩
  rw [← flipLine_involutive c,← he]
  have hu (e : Site p) : coordSite (siteCoord e) = e := siteEquiv.left_inv _
  rw [flipLine,lineCoord,lineCoord,hu]
  cases pos <;> rfl

/-- A single orientation suffices for the diagonal comparison at a
given local support. -/
theorem diagonal_inclusion_flip {pos : Bool} {S : Finset (LSite p)}
    (h : sitePlane pos S ⊆ weightLimit diagonalCost (endpointFamily pos S)) :
    sitePlane (!pos) S ⊆ weightLimit diagonalCost (endpointFamily (!pos) S) := by
  intro x hx
  have hx' := sitePlane_flip hx
  rw [Bool.not_not] at hx'
  have he := weightLimit_relabel flipLine_involutive.injective diagonalCost_flipLine
    (fun _ hy => endpointFamily_flip hy) (h hx')
  rwa [Function.comp_assoc,flipLine_involutive.comp_self,Function.comp_id] at he

end SymFun.HookRibbon.Circular
