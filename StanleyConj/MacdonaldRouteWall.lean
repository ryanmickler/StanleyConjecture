import StanleyConj.MacdonaldRouteStar

/-!
# The signed coefficient on the star of a route

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §3, Theorem 3, (9). We use the
unscaled word weights of *Flow polytopes for arbitrary inputs and a
positive formula for two shifts*, `fd31fdf:notes/bdd_kernel_flows.md`,
§1, (1). We clear by 1 minus the path monomial. In (9) the source
takes the word with the normalization of `6a0db2d:notes/bdd_route_faces.md`,
§1, then divides the cleared coefficient by η.
We retain the actual edge and block products, evaluating at the first
positive lift in place of rescaling the edge variables. The equality is
coefficientwise in the off-path flow, before summing coincident poles.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

namespace Route

open Classical Cone Diagonal

variable {n R d : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The flow with ones on the selected edges. This only records the
support for the block factors and need not itself be conserved. -/
def mask (S : Finset (Forward n R 0)) : Flow n R 0 := fun i => if i ∈ S then 1 else 0

/-- The edge and block coefficient after removing the monomial.
This is defined even for words for which a forbidden edge gives zero. -/
def supportWeight (κ : YoungDiagram) (S : Finset (Forward n R 0)) : QQt :=
  wordWeight κ (mask S) / ∏ i, edgeRatio i ^ (mask S i).toNat

/-- Each edge multiplier is a nonzero element of the parameter field. -/
theorem edgeRatio_ne (i : Forward n R 0) : edgeRatio i ≠ 0 := by
  rcases i with ⟨j,k⟩ | ⟨k,i⟩ | ⟨p,b⟩ | ⟨_,_,a⟩
  · exact one_ne_zero
  · exact one_ne_zero
  · cases b
    · exact div_ne_zero macT_ne_zero macQ_ne_zero
    · exact inv_ne_zero macT_ne_zero
  · exact Fin.elim0 a

/-- The signed term on any nonnegative flow separates into the coefficient
of its open face and the monomial of its actual amounts. -/
theorem factor_term (κ : YoungDiagram) (X Z : Fin n → QQt)
    {f : Flow n R 0} (hf : ∀ i, 0 ≤ f i) :
    wordWeight κ f * kernel X Z (margins f) =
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
  simp only [character, kernel, Pi.one_apply, one_pow, prod_const_one, mul_one] at he
  have hn : (∏ i, edgeRatio i ^ (g i).toNat) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (edgeRatio_ne i)
  unfold supportWeight character
  rw [← mul_assoc, div_mul_eq_mul_div, ← he, mul_div_cancel_right₀ _ hn]

variable (P : Route n R d)

/-- Once all edges of the pivot are positive, the support contains
exactly the path and the positive edges of the projection. -/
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

/-- The union of edges used by the other rays on the projected face,
together with the entire pivot. -/
def starSupport (D : (Option E → ℕ) →+ Flow n R 0) (S : Finset E) :=
  support P.unitFlow ∪ S.biUnion (fun e => support (ray (P.project D) e))

variable {P} {D : (Option E → ℕ) →+ Flow n R 0} {A : Finset (Finset (Option E))}

namespace Presentation

variable (H : P.Presentation D)
include H

/-- The support used by a projected face is exactly the support at
the first positive lift. It is independent of all positive multiplicities. -/
theorem starSupport_eq (a : E → ℕ) :
    P.starSupport D (live a) = support (P.translate (P.project D a) 1) := by
  have hp (b : E → ℕ) := (H.project_range _).mp ⟨b,rfl⟩
  have h := incidence_of_nonneg (P.project D) (fun e => (hp (Pi.single e 1)).1)
  rw [P.support_first (hp a), h a]
  rfl

/-- Each projected flow contributes once to the incident faces, with
its signed edge and block coefficient. -/
theorem star_coefficient (hA : Tiling D A) (κ : YoungDiagram)
    {f : Flow n R 0} (hf : P.Projected f) :
    ∑ S ∈ Cone.star A, supportWeight κ (P.starSupport D S) * cell (P.project D) S f =
      supportWeight κ (support (P.translate f 1)) := by
  obtain ⟨a,rfl⟩ := (H.project_range _).mpr hf
  have h := H.star_tiling hA
  obtain ⟨b,hb,he⟩ := h.cover a
  rw [← he, h.eval_cell (fun S => supportWeight κ (P.starSupport D S)) hb, H.starSupport_eq]

open PowerSeries in
/-- Theorem 3 coefficientwise at unit route character. The two displayed
coefficients evaluate the cleared linear polynomial at one. The right
side is the contribution of the open star at the specified projection. -/
theorem signed_star_wall (hA : Tiling D A) (κ : YoungDiagram)
    {f : Flow n R 0} (hf : P.Projected f) (x z : Fin n → QQt)
    (hw : character x z P.unitFlow = 1) :
    let F := (1 - X) * PowerSeries.mk (P.term κ x z f)
    coeff 0 F + coeff 1 F =
      (∑ S ∈ Cone.star A, supportWeight κ (P.starSupport D S) * cell (P.project D) S f) *
        character x z (P.translate f 1) := by
  dsimp only
  rw [H.star_coefficient hA κ hf, P.fibre_wall hf κ x z hw]
  exact factor_term κ x z (P.translate_nonneg hf 1)

/-- At a character of the projected lattice away from every remaining
pole, two integral triangulations give the same finite rational star sum.
This compares each of them directly, without a triangulation average. -/
theorem star_sum_eq {B : Finset (Finset (Option E))} (hA : Tiling D A) (hB : Tiling D B)
    (κ : YoungDiagram) (χ : Flow n R 0 → QQt) (h0 : χ 0 = 1)
    (hm : ∀ a b, χ (a+b) = χ a * χ b) (hne : ∀ e, χ (ray (P.project D) e) ≠ 1) :
    ∑ S ∈ Cone.star A, supportWeight κ (P.starSupport D S) *
      ∏ e ∈ S, χ (ray (P.project D) e) / (1 - χ (ray (P.project D) e)) =
    ∑ S ∈ Cone.star B, supportWeight κ (P.starSupport D S) *
      ∏ e ∈ S, χ (ray (P.project D) e) / (1 - χ (ray (P.project D) e)) := by
  refine (H.star_tiling hA).compare (H.star_tiling hB) χ h0 hm hne
    (fun S => supportWeight κ (P.starSupport D S))
    (fun S => supportWeight κ (P.starSupport D S)) ?_
  intro a b _ _ he
  rw [H.starSupport_eq, H.starSupport_eq, he]

end Presentation

end Route

end MacdonaldFlow.Wall
