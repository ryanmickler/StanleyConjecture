import StanleyConj.MacdonaldRouteStar

/-!
# The signed coefficient on the star of a route

This module identifies the restriction of the signed lattice sum to the wall of a route with
the sum over the faces incident to that route, coefficientwise in the projected flow,
`MacdonaldFlow.Wall.Route.Presentation.signed_star_wall`. It also proves that two integral
triangulations give the same evaluated star sum,
`MacdonaldFlow.Wall.Route.Presentation.star_sum_eq`.

**Objects.** Use the forward graph `MacdonaldFlow.Forward n R 0`, a route P with its projected
cone, translates f_ℓ, unit flow 1_P, ratios ζ(e), word weights ω_κ, character χ and terms a_ℓ
(`MacdonaldRouteFibre`, `MacdonaldRouteSeries`), and a route presentation D with its projected
map D_P and the star st(A) of the route in a tiling A (`MacdonaldRouteStar`). For a flow f,
its support supp f (`MacdonaldFlow.Wall.Diagonal.support f`) is the set of edges with a
positive value.

* For a set S of edges, 1_S (`MacdonaldFlow.Wall.Route.mask S`) is the flow with value 1 on S
  and 0 elsewhere, and the support weight is σ_κ(S) := ω_κ(1_S)/∏_{e ∈ S} ζ(e)
  (`MacdonaldFlow.Wall.Route.supportWeight κ S`). It depends only on the set S.
* For a face S of the star, H(S) (`MacdonaldFlow.Wall.Route.starSupport P D S`) is the union of
  the edges of P and the supports of the projected rays of S.

**Main results.**

* `MacdonaldFlow.Wall.Route.factor_term`: for every nonnegative flow f, the word weight ω_κ(f)
  times the boundary monomial of f equals σ_κ(supp f) χ(f).
* `MacdonaldFlow.Wall.Route.Presentation.signed_star_wall`: let A be a tiling of D and let
  χ(1_P) = 1. For f in the projected cone, the value at y = 1 of the cleared fibre series
  (1 − y) ∑_ℓ a_ℓ y^ℓ, which is the sum of its coefficients of degrees 0 and 1, equals
  ∑_{S ∈ st(A)} σ_κ(H(S)) 𝟙_S(f) times χ(f_1), the character of the first positive translate.
  Here 𝟙_S is the indicator of the open cone of S for D_P.
* `MacdonaldFlow.Wall.Route.Presentation.star_sum_eq`: at a character ψ of the flow lattice
  with ψ(0) = 1 and ψ(ρ_e) ≠ 1 for every projected ray ρ_e, two tilings of D give the same
  finite star sum ∑_{S ∈ st(A)} σ_κ(H(S)) ∏_{e ∈ S} ψ(ρ_e)/(1 − ψ(ρ_e)).

**Relation to the source.** Equation (9) of the source uses a word rescaled as in §1 of the
route-face note and divides the cleared coefficient by η. Here the unscaled word weights of
`MacdonaldFlowWeights` are used, and the coefficient is evaluated at the first positive lift
instead of rescaling the edge variables. The statement holds for each projected flow
separately, before poles that coincide after specialization are grouped. That grouping
(Theorem 4 of the source) has a written proof only, and a single projected star can have poles
at the physical nodes.

**Sources.** Theorem 3, equation (9), in §3 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md` (commit `b0e09dd`), the word weights (1) in §1 of the note
*Flow polytopes for arbitrary inputs and a positive formula for two shifts*,
`bdd_kernel_flows.md` (commit `fd31fdf`), and the normalization in §1 of the note *The kernel on
each open face of a route triangulation*, `bdd_route_faces.md` (commit `6a0db2d`). All three
notes are on the unpushed branch `codex/bdd-circular-lattice`. On this branch the subsection "The
signed star on the forward graph" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records the Lean results.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

namespace Route

open Classical OpenCone Diagonal

variable {n R d : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The mask flow 1_S with value 1 on the edges of S and 0 elsewhere. It records a support for
the block factors and need not be conserved. -/
def mask (S : Finset (Forward n R 0)) : Flow n R 0 := fun i => if i ∈ S then 1 else 0

/-- The support weight σ_κ(S) := ω_κ(1_S)/∏_{e ∈ S} ζ(e) of a set S of edges for the word κ, where
ω_κ(1_S) is the word weight of the mask flow of S and ζ(e) is the ratio of the edge e. Every
nonnegative flow f with support S has word weight ω_κ(f) = σ_κ(S) ∏_e ζ(e)^{f(e)}, by
`factor_term` with all nodes equal to 1. It is defined also when a type B edge inside a block
makes the weight zero. -/
def supportWeight (κ : YoungDiagram) (S : Finset (Forward n R 0)) : QQt :=
  wordWeight κ (mask S) / ∏ i, edgeRatio i ^ (mask S i).toNat

/-- Every edge ratio ζ(e) is nonzero in ℚ(q, t). -/
theorem edgeRatio_ne (i : Forward n R 0) : edgeRatio i ≠ 0 := by
  rcases i with ⟨j,k⟩ | ⟨k,i⟩ | ⟨p,b⟩ | ⟨_,_,a⟩
  · exact one_ne_zero
  · exact one_ne_zero
  · cases b
    · exact div_ne_zero macT_ne_zero macQ_ne_zero
    · exact inv_ne_zero macT_ne_zero
  · exact Fin.elim0 a

/-- For every word κ and every nonnegative flow f, the word weight of f times its boundary monomial
equals σ_κ(supp f) χ(f), the support weight of the support of f times the character of f. The
proof applies `term_add` to f and to the mask flow of its support in both orders. -/
theorem factor_term (κ : YoungDiagram) (X Z : Fin n → QQt)
    {f : Flow n R 0} (hf : ∀ i, 0 ≤ f i) :
    wordWeight κ f * marginMonomial X Z (margins f) =
      supportWeight κ (support f) * character X Z f := by
  let g := mask (support f)
  have hg (i) : 0 ≤ g i := by simp [g, mask]; split <;> simp
  have hs (i) (h : f i = 0) : g i = 0 := by simp [g, mask, support, h]
  have ht (i) (h : g i = 0) : f i = 0 := by
    by_contra hn
    have hp : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hn)
    simp [g, mask, support, hp] at h
  have hx := term_add κ 1 1 hf hg hs
  have hy := term_add κ 1 1 hg hf ht
  rw [add_comm g f] at hy
  have he := hx.symm.trans hy
  simp only [character, marginMonomial, Pi.one_apply, one_pow, prod_const_one, mul_one] at he
  have hn : (∏ i, edgeRatio i ^ (g i).toNat) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (edgeRatio_ne i)
  unfold supportWeight character
  rw [← mul_assoc, div_mul_eq_mul_div, ← he, mul_div_cancel_right₀ _ hn]

variable (P : Route n R d)

/-- If f lies in the projected cone, the support of the first positive translate of f is the union
of the route edges and the support of f. -/
theorem support_first {f : Flow n R 0} (hf : P.Projected f) :
    support (P.translate f 1) = support P.unitFlow ∪ support f := by
  ext i
  simp only [support, mem_filter, mem_univ, true_and, mem_union]
  by_cases hi : i ∈ Set.range P.edge
  · obtain ⟨h,rfl⟩ := hi
    rw [translate, unitFlow, P.restore_on, P.restore_on, hf.2.1, Pi.zero_apply]
    have := P.base_nonneg f h
    omega
  · rw [translate, unitFlow, P.restore_off _ _ _ hi, P.restore_off _ _ _ hi, Pi.zero_apply]
    simp

/-- The edges H(S) used by a face S of the star: the union of the route edges and the supports of
the projected rays of the labels in S. -/
def starSupport (D : (Option E → ℕ) →+ Flow n R 0) (S : Finset E) :=
  support P.unitFlow ∪ S.biUnion (fun e => support (ray (P.project D) e))

variable {P} {D : (Option E → ℕ) →+ Flow n R 0} {A : Finset (Finset (Option E))}

namespace Presentation

variable (H : P.Presentation D)
include H

/-- Under a route presentation, for every amount vector a on the other paths, the edges used by the
face supp a equal the support of the first positive translate of the projected flow D_P(a).
They do not depend on the positive amounts. -/
theorem starSupport_eq (a : E → ℕ) :
    P.starSupport D (live a) = support (P.translate (P.project D a) 1) := by
  have hp (b : E → ℕ) := (H.project_range _).mp ⟨b,rfl⟩
  have h := incidence_of_nonneg (P.project D) (fun e => (hp (Pi.single e 1)).1)
  rw [P.support_first (hp a), h a]
  rfl

/-- Under a route presentation, let A be a tiling of D and let f lie in the projected cone. Then
∑_{S ∈ st(A)} σ_κ(H(S)) 𝟙_S(f) = σ_κ(supp f_1), where 𝟙_S is the indicator of the open cone of
S for the projected map and f_1 is the first positive translate of f. Exactly one face of the
star contains f. -/
theorem star_coefficient (hA : Tiling D A) (κ : YoungDiagram)
    {f : Flow n R 0} (hf : P.Projected f) :
    ∑ S ∈ OpenCone.star A, supportWeight κ (P.starSupport D S) * cell (P.project D) S f =
      supportWeight κ (support (P.translate f 1)) := by
  obtain ⟨a,rfl⟩ := (H.project_range _).mpr hf
  have h := H.star_tiling hA
  obtain ⟨b,hb,he⟩ := h.cover a
  rw [← he, h.eval_cell (fun S => supportWeight κ (P.starSupport D S)) hb, H.starSupport_eq]

open PowerSeries in
/-- The signed coefficient at the wall of a route, Theorem 3 of the note `bdd_route_walls.md`, §3,
for one projected flow (unpushed branch `codex/bdd-circular-lattice`, commit `b0e09dd`). Under a
route presentation, let A be a tiling of D, let f lie in the projected cone, and let
χ(1_P) = 1. Then the sum of the coefficients of degrees 0 and 1 of (1 − y) ∑_ℓ a_ℓ y^ℓ, where
a_ℓ is the term of the ℓ-th translate and y the formal variable, equals
(∑_{S ∈ st(A)} σ_κ(H(S)) 𝟙_S(f)) χ(f_1), with f_1 the first positive translate of f. The
proof combines `fibre_wall`, `star_coefficient` and `factor_term`. -/
theorem signed_star_wall (hA : Tiling D A) (κ : YoungDiagram)
    {f : Flow n R 0} (hf : P.Projected f) (x z : Fin n → QQt)
    (hw : character x z P.unitFlow = 1) :
    let F := (1 - X) * PowerSeries.mk (P.term κ x z f)
    coeff 0 F + coeff 1 F =
      (∑ S ∈ OpenCone.star A, supportWeight κ (P.starSupport D S) * cell (P.project D) S f) *
        character x z (P.translate f 1) := by
  dsimp only
  rw [H.star_coefficient hA κ hf, P.fibre_wall hf κ x z hw]
  exact factor_term κ x z (P.translate_nonneg hf 1)

/-- Independence of the triangulation. Under a route presentation, let A and B be tilings of D and
let χ be a character of the flow lattice with χ(0) = 1 and χ(ρ_e) ≠ 1 for every projected
ray ρ_e. Then ∑_{S ∈ st(A)} σ_κ(H(S)) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)) equals the same sum over the
star of B. Both stars are tilings of the projected map by `star_tiling`, and
the weight of a face depends only on its projected points by `starSupport_eq`, so
`MacdonaldFlow.Wall.OpenCone.Tiling.compare` applies. No average over triangulations is used. -/
theorem star_sum_eq {B : Finset (Finset (Option E))} (hA : Tiling D A) (hB : Tiling D B)
    (κ : YoungDiagram) (χ : Flow n R 0 → QQt) (h0 : χ 0 = 1)
    (hm : ∀ a b, χ (a+b) = χ a * χ b) (hne : ∀ e, χ (ray (P.project D) e) ≠ 1) :
    ∑ S ∈ OpenCone.star A, supportWeight κ (P.starSupport D S) *
      ∏ e ∈ S, χ (ray (P.project D) e) / (1 - χ (ray (P.project D) e)) =
    ∑ S ∈ OpenCone.star B, supportWeight κ (P.starSupport D S) *
      ∏ e ∈ S, χ (ray (P.project D) e) / (1 - χ (ray (P.project D) e)) := by
  refine (H.star_tiling hA).compare (H.star_tiling hB) χ h0 hm hne
    (fun S => supportWeight κ (P.starSupport D S))
    (fun S => supportWeight κ (P.starSupport D S)) ?_
  intro a b _ _ he
  rw [H.starSupport_eq, H.starSupport_eq, he]

end Presentation

end Route

end MacdonaldFlow.Wall
