import StanleyConj.HookRibbonScaledDiagram

/-!
# One Euler product per circular interval

Equations (3)–(5) of `notes/hook_family/scaled_dilation.md` at `da87d9f`.
Use the same partition for every profile. The squarefree initial ideal
is the one proved in `HookRibbonNonnegativity`.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Circular Shelling Finset Geo UnionCorr UnionCorr.StairTC Nodal

/-- A fixed Boolean interval partition of the circular complex. Its
two endpoints are retained to compute the matrix Laurent shifts. -/
structure Partition (a b : ℕ) where
  /-- Number of intervals. -/
  n : ℕ
  /-- Top faces. -/
  F : Fin n → Finset (Site (a+b+1))
  /-- Required sites of each interval. -/
  R : Fin n → Finset (Site (a+b+1))
  /-- The top faces enumerate the facets. -/
  facets : univ.image F = circularFacets a b
  /-- Each face belongs to exactly one interval. -/
  intervals : BooleanIntervals R F

namespace Partition

variable {a b : ℕ} (P : Partition a b) (T : Diagram a b)
  {σ : Type} [Fintype σ] (D : Axes σ (a+b+1))

/-- The circular interval theorem gives a partition for every rank pair. -/
theorem exists_partition (a b : ℕ) : Nonempty (Partition a b) := by
  obtain ⟨n,F,R,hf,hr⟩ := circularIntervals_holds a b
  exact ⟨⟨n,F,R,hf,hr⟩⟩

/-- Universal shift of a matrix interval, before the physical substitution. -/
def unit (k : Fin P.n) := shift sitePos siteExp (P.R k) (P.F k)

/-- The interval exponent after including the normal factors and Claim K. -/
def power (k : Fin P.n) (j : Dir (a+b+1)) : ℤ :=
  outside T.normals T.C T.B j + matrixDegree T.x T.y (P.unit k) j

/-- Plane restriction of the full interval exponent. -/
def physicalPower (k : Fin P.n) : Plane := P.power T k ∘ (plane _).dir

/-- Linear equations and matrix entries in one index type. -/
abbrev SiteIndex := NormalIndex T.μ T.lam T.arm T.leg ⊕ Site (a+b+1)

/-- All linear normals and the matrix sites outside this facet. -/
def omitted (k : Fin P.n) : Finset (SiteIndex T) :=
  univ.disjSum (univ \ P.F k)

/-- Exponents of the oriented binomial on each site. -/
def oriented (e : SiteIndex T) : σ →₀ ℕ :=
  Sum.elim (fun i => normal D (T.normals i)) (chamber D T.x T.y).siteWeight e

/-- Each oriented character involves a plane variable, even with all the
additional variables specialized to one. -/
theorem oriented_ne (e : SiteIndex T) : oriented T D e ≠ 0 := by
  cases e with
  | inl i => exact normal_ne D (T.signs i)
  | inr i => exact (chamber D T.x T.y).siteWeight_ne_zero i

/-- Both counts are constant across the intervals of a given rank pair. -/
theorem counts (k : Fin P.n) :
    (univ \ P.F k).card = (a+b+1)^2+1 ∧
    negOutside sitePos (P.F k) = negativeCount a b := by
  exact card_outside (show P.F k ∈ circularFacets a b from
    P.facets ▸ mem_image_of_mem P.F (mem_univ k))

/-- The matrix and normal equations together contribute exactly `2N` factors. -/
theorem omitted_card (k : Fin P.n) : (P.omitted T k).card = 2 * T.lam.size := by
  obtain ⟨A⟩ := TangentCoordinates.nonempty T.μ T.hook T.lam
  rw [omitted, card_disjSum, card_univ, (P.counts k).1]
  simpa [NormalIndex] using normal_card A T.le T.size (a := a) (b := b) rfl rfl T.sq

/-- The sign exponent includes the coefficient normalization, the normal
orientations and the inverse matrix sites outside each facet. -/
def signPower := T.lam.size + lower T.normals + negativeCount a b

set_option maxHeartbeats 800000 in
/-- The actual K-polynomial of the section is the interval sum on any
of the scaled axes. This includes the unsigned monomial of Claim K. -/
theorem formula :
    T.sectionCoefficient D = (-1)^signPower T *
      ∑ k, laurent (P.power T k ∘ D.dir) *
        ∏ e ∈ P.omitted T k, (1 - character (oriented T D e)) := by
  let c := chamber D T.x T.y
  have hi := (pivotSquarefreeInitial_iff.mp (pivotSquarefreeInitial_holds a b)).2
  have he : circularFaces a b = faces P.F := (faces_eq_circularFaces P.facets).symm
  have hm := interval_character c P.intervals (fun k => (P.counts k).2)
  rw [← he, ← hi.matrixNumerator_eq c.admissible] at hm
  change matrixK a b c = _ at hm
  rw [Diagram.sectionCoefficient, external_eq D _ _ _ T.signs, hm, signPower, pow_add _ (T.lam.size + lower T.normals) (negativeCount a b)]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hu : P.power T k ∘ D.dir = outside T.normals T.C T.B ∘ D.dir +
      c.integralWeight (P.unit k) := by
    funext j
    simp [power, c, chamber_shift]
  rw [hu, laurent_add, omitted, prod_disjSum]
  simp only [oriented, Sum.elim_inl, Sum.elim_inr, unit]
  unfold c
  ac_rfl

/-- The plane coefficient pins the sign and the individual exponents.
Exactly `choose (a+b) b` intervals have no plane shift. -/
theorem plane_bounds : (∀ k, 0 ≤ P.physicalPower T k) ∧ Even (signPower T) ∧
    (atOrigin (P.physicalPower T)).card = (a+b).choose b := by
  obtain ⟨Q,hQ,_⟩ := macdonald1995_vi_eq_4_7_exists_unique
  have hg := P.formula T (plane _)
  rw [T.physical hQ] at hg
  have hres := MacZero.hasRes_macPair hQ T.μ T.hook T.lam
  have he : lrCoeff T.μ T.hook T.lam = ((a+b).choose b : ℚ) := by
    have hs := T.size
    rw [Diagram.hook, size_hookShape] at hs
    exact lrCoeff_hook_of_edges T.le T.sq (by omega) rfl rfl
  rw [he] at hres
  have hc : 0 < ((a+b).choose b : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : b ≤ a+b)
  obtain ⟨hx,hs,hc'⟩ := plane_minimum (signPower T) (P.physicalPower T)
    (oriented T (plane _)) (P.omitted T) (oriented_ne T (plane _))
    hg (macPair_is_polynomial hQ _ _ _) hres hc
  exact ⟨hx, hs, by exact_mod_cast hc'⟩

end Partition
end SymFun.HookRibbon.Scaled
