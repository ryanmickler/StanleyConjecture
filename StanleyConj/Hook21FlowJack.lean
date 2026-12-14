import StanleyConj.Hook21FlowForest
import Mathlib.RingTheory.LaurentSeries

/-!
# The Jack degeneration of the hook lattice factor

This module takes the hook μ = (2,1^k) as the first input; the project's main convention takes
ν = (2,1^k). Notation is as in `Hook21FlowMeszaros`, `Hook21FlowWall` and `Hook21FlowForest`:
E is the lattice square of n × n boxes, a triangulation D of ∇ₙ is one in Lean's sense, #V(G)
is the number of rows and columns met by a set G of boxes, c(G) := #V(G) − |G| is its number
of connected components on the faces of D, and W_b is the double star of a box b, that is b
together with the other boxes of its row and column.

## The Jack data

Fix a field K, z, x ∈ Kⁿ and β ∈ K.

* tᵢⱼ := zᵢ + xⱼ is the Jack upper hook of the box (i,j) (`jackNode`). The matrix t has
  tropical rank one, and the Jack lower hook is t − β. In Mickler's hook dictionary the Jack
  upper hook is the limit of (1 − M)/(1 − 𝗍) for the Macdonald monomial M, and the two Jack
  hooks differ by β = α − 1.
* x^J_e := −β/tₑ are the Jack Mészáros variables (`jackVariable`), the variables of the volume
  case of `def:kernel`. They satisfy 1 + x^J_e = (tₑ − β)/tₑ, the ratio of the lower to the
  upper Jack hook (`one_add_jackVariable`), as the Macdonald variables satisfy `def:etaB`.
* The Jack lattice factor of a triangulation D is
  𝔤^J_n := n + Σ_{G ∈ D, G ≠ ∅, c(G) = 1} ∏_{e ∈ G} x^J_e (`jackLatticeFactor`). It is the
  formula of `def:gfrak` at η = 0 in the variables x^J: there Λₙ(0) = n, and the factor
  η^{c(G) − 1} removes every face with more than one component.
* The cleared Jack face sum is J_D := n ∏_{e ∈ E} tₑ + Σ_{G ∈ D, G ≠ ∅, c(G) = 1}
  (−β)^{|G|} ∏_{e ∉ G} tₑ (`jackFaceSum`). It equals (∏ₑ tₑ) · 𝔤^J_n when every tₑ is nonzero
  (`jackFaceSum_eq_latticeFactor`), and it has no denominators.

## Main results

* `Triangulation.jackFaceSum_eq`: J_D = J_{D'} for any two triangulations D and D', for all
  z, x and β.
* `Triangulation.jack_wall_factorization`: if t_b = 0 for a box b, then for every
  triangulation D

    J_D = −β · ∏_{e ∈ W_b ∖ {b}} (tₑ − β) · ∏_{e ∉ W_b} tₑ,

  with lower hooks on the double star of b and upper hooks elsewhere. This is the Jack form of
  `thm:gwallsub` (`mickler2026_lattice_wall_factorization`).
* `Triangulation.jack_meszaros_wall_factorization`: if β ≠ 0, t_b = 0 and tₑ ≠ 0 for e ≠ b,
  then the coefficient of x^J_b in 𝔤^J_n is ∏_{e ∈ W_b ∖ {b}} (1 + x^J_e). This is the Jack
  form of `thm:wallfacttri` (`Triangulation.mickler2026_wall_factorization`).
* `Triangulation.jackTreeSum_eq`: over an infinite field, each coefficient of J_D as a
  polynomial in β is the same for every triangulation. The coefficient of β^j is (−1)^j times
  the sum of ∏_{e ∉ G} tₑ over the faces G with j boxes and one component.
* `Triangulation.jackVolumeSum_eq`: over an infinite field and with every tₑ nonzero, the
  volume sum φₙ^D := Σ_G ∏_{e ∈ G} x^J_e over the faces with 2n − 1 boxes, the right side of
  `thm:volume` for a triangulation, is the same for every triangulation.

## The degeneration

The proofs deduce both results from the lattice identities, which hold over every field. Work
in the field of Laurent series in ε over K. Put Zᵢ := 1 − zᵢε, Xⱼ := (1 + xⱼε)⁻¹ and
B := 1 + βε, so η = 1 − B = −βε. Then Mᵢⱼ = ZᵢXⱼ has rank one,

  1 − Mₑ = ε tₑ (1 + xⱼε)⁻¹  and  1 − B Mₑ = ε (tₑ − β + β zᵢ ε)(1 + xⱼε)⁻¹,

and M_b = 1 exactly when t_b = 0. Take the bounded sum with the weight Σₙ written without
division, Σₙ(0) = Σ_{k<n} (1 − η)^k and Σₙ(h) = η^{h−1} for h > 0. Its term for a face G of D
is ε^{n² + c(G) − 1} times a power series whose constant term is the term of G in J_D when
c(G) = 1 (`coeff_face`), and the empty face gives ε^{n²} times a series with constant term
n ∏ tₑ. So the coefficient of ε^{n²} in the face form of the bounded sum
(`Triangulation.bounded_eq_faces`) is J_D. The bounded sum does not depend on D, which gives
the first result. On the wall, `cleared_wall` writes the bounded sum as η ∏_{W_b ∖ {b}}
(1 − B Mₑ) ∏_{e ∉ W_b} (1 − Mₑ), whose coefficient of ε^{n²} is the right side of the second.

**Sources.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`): the hook dictionary
of §`sec:notation`, the volume and lattice variables of `def:kernel`, `def:gfrak`, `def:etaB`
and `thm:gwallsub`. The manuscript proves the volume case by integrating the kernel over the
cells of its fractional subdivision (`lem:evalvol`, `thm:volume`). `Hook21FlowVolume` proves
the volume case for a triangulation, for real hooks tₑ > 0. Mickler's draft *One decomposition
and two kernels* (`hidden_structure_2/two_kernels.tex`, August 2026) treats the Jack point B = 1, where η = 0
and only connected faces contribute (`eq:K-jack`). The root polytope is that of Kálmán and
Postnikov, *Root polytopes, Tutte polynomials, and a duality theorem for bipartite graphs*,
Proc. Lond. Math. Soc. 114 (2017) (see `Hook21FlowPolytope`). The Jack face sum, the results
above and the degeneration argument are ours. The manuscript obtains the triangulation
independence of φₙ from the integral, as does `Triangulation.mickler2026_volume_expansion`. The
proof here is algebraic, holds over any infinite field and does not use the integral.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook

variable {n : ℕ} {K : Type} [Field K]

/-- The Jack upper hook tᵢⱼ := zᵢ + xⱼ of the box (i,j), where row i is a sink and column j a
source. The matrix t has tropical rank one. -/
def jackNode (x z : Fin n → K) (e : Box n) : K := z e.1 + x e.2

/-- The term of a set G of boxes in the cleared Jack face sum: n ∏ₑ tₑ for G = ∅,
(−β)^{|G|} ∏_{e ∉ G} tₑ when G is nonempty and #V(G) = |G| + 1, and 0 otherwise. -/
def jackFaceTerm (β : K) (t : Box n → K) (G : Finset (Box n)) : K :=
  if G = ∅ then (n : K) * ∏ e, t e
  else if vertices G = G.card + 1 then (-β) ^ G.card * ∏ e ∈ univ \ G, t e else 0

/-- The cleared Jack face sum J_D := Σ_{G ∈ D} (term of G) of a triangulation D:
n ∏ₑ tₑ + Σ_{G ∈ D, G ≠ ∅, c(G) = 1} (−β)^{|G|} ∏_{e ∉ G} tₑ. -/
def jackFaceSum (D : Triangulation n) (β : K) (t : Box n → K) : K :=
  ∑ G ∈ D.faces, jackFaceTerm β t G

/-- The Jack Mészáros variable x^J_e := −β/tₑ, the variable of the volume case of
`def:kernel`. -/
def jackVariable (β : K) (t : Box n → K) (e : Box n) : K := -β / t e

/-- The term of a set G of boxes in the Jack lattice factor: n for G = ∅, ∏_{e ∈ G} x^J_e
when G is nonempty and #V(G) = |G| + 1, and 0 otherwise. -/
def jackLatticeTerm (β : K) (t : Box n → K) (G : Finset (Box n)) : K :=
  if G = ∅ then (n : K)
  else if vertices G = G.card + 1 then ∏ e ∈ G, jackVariable β t e else 0

/-- The Jack lattice factor 𝔤^J_n := n + Σ_{G ∈ D, G ≠ ∅, c(G) = 1} ∏_{e ∈ G} x^J_e of a
triangulation D. It is `def:gfrak` at η = 0 in the variables x^J. -/
def jackLatticeFactor (D : Triangulation n) (β : K) (t : Box n → K) : K :=
  ∑ G ∈ D.faces, jackLatticeTerm β t G

/-- If tₑ ≠ 0, then 1 + x^J_e = (tₑ − β)/tₑ, the ratio of the lower to the upper Jack hook.
This is the Jack form of `def:etaB`. -/
theorem one_add_jackVariable (β : K) (t : Box n → K) {e : Box n} (he : t e ≠ 0) :
    1 + jackVariable β t e = (t e - β) / t e := by
  rw [jackVariable]
  field_simp
  ring

/-- If every tₑ is nonzero, the term of G in J_D is (∏ₑ tₑ) times its term in 𝔤^J_n. -/
theorem jackFaceTerm_eq (β : K) {t : Box n → K} (ht : ∀ e, t e ≠ 0) (G : Finset (Box n)) :
    jackFaceTerm β t G = (∏ e, t e) * jackLatticeTerm β t G := by
  unfold jackFaceTerm jackLatticeTerm
  split_ifs with h0 hv
  · ring
  · simp only [jackVariable, prod_div_distrib, prod_const]
    rw [← prod_sdiff (subset_univ G)]
    have hG : ∏ e ∈ G, t e ≠ 0 := prod_ne_zero_iff.mpr fun e _ => ht e
    field_simp
  · ring

/-- If every tₑ is nonzero, then J_D = (∏ₑ tₑ) · 𝔤^J_n. -/
theorem jackFaceSum_eq_latticeFactor (D : Triangulation n) (β : K) {t : Box n → K}
    (ht : ∀ e, t e ≠ 0) :
    jackFaceSum D β t = (∏ e, t e) * jackLatticeFactor D β t := by
  rw [jackFaceSum, jackLatticeFactor, mul_sum]
  exact sum_congr rfl fun G _ => jackFaceTerm_eq β ht G

namespace JackDegeneration

open PowerSeries

/-- The series Zᵢ := 1 − zᵢε. -/
def sinkSeries (z : Fin n → K) (i : Fin n) : K⟦X⟧ := 1 - C (z i) * X

/-- The series 1 + xⱼε, the inverse of Xⱼ. -/
def sourceInvSeries (x : Fin n → K) (j : Fin n) : K⟦X⟧ := 1 + C (x j) * X

/-- The series Xⱼ := (1 + xⱼε)⁻¹. -/
def sourceSeries (x : Fin n → K) (j : Fin n) : K⟦X⟧ := (sourceInvSeries x j)⁻¹

/-- The rank-one series Mᵢⱼ := ZᵢXⱼ of the box (i,j). -/
def boxSeries (x z : Fin n → K) (e : Box n) : K⟦X⟧ := sinkSeries z e.1 * sourceSeries x e.2

/-- The series η := −βε, so that B = 1 − η = 1 + βε. -/
def etaSeries (β : K) : K⟦X⟧ := -(C β * X)

/-- The weight Σₙ written without division: Σₙ(0) = Σ_{k<n} (1 − η)^k and Σₙ(h) = η^{h−1} for
h > 0. -/
def weightSeries (n : ℕ) (β : K) (h : ℕ) : K⟦X⟧ :=
  if h = 0 then ∑ k ∈ range n, (1 - etaSeries β) ^ k else etaSeries β ^ (h - 1)

/-- The cleared term Σₙ(#V(G)) ∏_{e ∈ G} Mₑ ∏_{e ∉ G} (1 − Mₑ) of a set G of boxes. -/
def faceSeries (β : K) (x z : Fin n → K) (G : Finset (Box n)) : K⟦X⟧ :=
  weightSeries n β (vertices G) * (∏ e ∈ G, boxSeries x z e) * ∏ e ∈ univ \ G, (1 - boxSeries x z e)

theorem constantCoeff_sourceInvSeries (x : Fin n → K) (j : Fin n) :
    constantCoeff (sourceInvSeries x j) = 1 := by
  simp [sourceInvSeries]

theorem constantCoeff_sourceSeries (x : Fin n → K) (j : Fin n) :
    constantCoeff (sourceSeries x j) = 1 := by
  rw [sourceSeries, constantCoeff_inv, constantCoeff_sourceInvSeries, inv_one]

theorem constantCoeff_boxSeries (x z : Fin n → K) (e : Box n) :
    constantCoeff (boxSeries x z e) = 1 := by
  simp [boxSeries, sinkSeries, constantCoeff_sourceSeries]

theorem sourceInvSeries_mul_sourceSeries (x : Fin n → K) (j : Fin n) :
    sourceInvSeries x j * sourceSeries x j = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_sourceInvSeries]; exact one_ne_zero)

/-- 1 − Mₑ = ε · tₑ Xⱼ. -/
theorem one_sub_boxSeries (x z : Fin n → K) (e : Box n) :
    1 - boxSeries x z e = X * (C (jackNode x z e) * sourceSeries x e.2) := by
  calc 1 - boxSeries x z e
      = sourceInvSeries x e.2 * sourceSeries x e.2 - sinkSeries z e.1 * sourceSeries x e.2 := by
        rw [sourceInvSeries_mul_sourceSeries, boxSeries]
    _ = X * (C (jackNode x z e) * sourceSeries x e.2) := by
        simp only [sourceInvSeries, sinkSeries, jackNode, map_add]
        ring

/-- 1 − B Mₑ = ε · (tₑ − β + β zᵢ ε) Xⱼ, where B = 1 − η. -/
theorem one_sub_mul_boxSeries (β : K) (x z : Fin n → K) (e : Box n) :
    1 - (1 - etaSeries β) * boxSeries x z e =
      X * ((C (jackNode x z e - β) + C (β * z e.1) * X) * sourceSeries x e.2) := by
  calc 1 - (1 - etaSeries β) * boxSeries x z e
      = sourceInvSeries x e.2 * sourceSeries x e.2 -
          (1 - etaSeries β) * (sinkSeries z e.1 * sourceSeries x e.2) := by
        rw [sourceInvSeries_mul_sourceSeries, boxSeries]
    _ = _ := by
        simp only [sourceInvSeries, sinkSeries, etaSeries, jackNode, map_add, map_sub, map_mul]
        ring

/-- If t_b = 0, then M_b = 1. -/
theorem boxSeries_eq_one (x z : Fin n → K) {b : Box n} (hb : jackNode x z b = 0) :
    boxSeries x z b = 1 := by
  have hz : z b.1 = -x b.2 := eq_neg_of_add_eq_zero_left hb
  have : sinkSeries z b.1 = sourceInvSeries x b.2 := by
    simp only [sinkSeries, sourceInvSeries, hz, map_neg]
    ring
  rw [boxSeries, this, sourceInvSeries_mul_sourceSeries]

/-- For N ≤ d, the coefficient of ε^N in ε^d f is the constant term of f when d = N and 0
otherwise. -/
theorem coeff_X_pow_mul_of_le {N d : ℕ} (h : N ≤ d) (f : K⟦X⟧) :
    coeff N (X ^ d * f) = if d = N then constantCoeff f else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hd : d = N
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply]
  · have hdN : ¬d ≤ N := by omega
    simp [hdN, hd]

theorem card_boxes : Fintype.card (Box n) = n * n := by
  simp [Box]

/-- The product of the upper factors outside G: ∏_{e ∉ G} (1 − Mₑ) = ε^{n² − |G|} ∏_{e ∉ G} tₑXⱼ. -/
theorem prod_outside (x z : Fin n → K) (G : Finset (Box n)) :
    ∏ e ∈ univ \ G, (1 - boxSeries x z e) =
      X ^ (n * n - G.card) * ∏ e ∈ univ \ G, (C (jackNode x z e) * sourceSeries x e.2) := by
  rw [prod_congr rfl fun e _ => one_sub_boxSeries x z e, prod_mul_distrib, prod_const,
    card_univ_sdiff, card_boxes]

/-- A nonempty set of boxes has at least one connected component. -/
theorem components_pos {G : Finset (Box n)} (hG : G ≠ ∅) : 0 < Nat.card (Components G) := by
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hG
  have : Nonempty (Components G) := ⟨Quot.mk _ (rowEnd ⟨e, he⟩)⟩
  exact Nat.card_pos

/-- For a face G of D, the coefficient of ε^{n²} in the cleared term of G is the term of G in
the Jack face sum J_D. The term has order n² + c(G) − 1 in ε, so only the empty face and the
faces with one component contribute. -/
theorem coeff_face (D : Triangulation n) (β : K) (x z : Fin n → K) {G : Finset (Box n)}
    (hG : G ∈ D.faces) :
    coeff (n * n) (faceSeries β x z G) = jackFaceTerm β (jackNode x z) G := by
  have hcard : G.card ≤ n * n := card_boxes (n := n) ▸ card_le_univ G
  unfold faceSeries jackFaceTerm
  rw [prod_outside]
  by_cases h0 : G = ∅
  · subst h0
    have hw : weightSeries n β (vertices (∅ : Finset (Box n))) =
        ∑ k ∈ range n, (1 - etaSeries β) ^ k := by simp [weightSeries]
    simp only [hw, ↓reduceIte, prod_empty, mul_one, card_empty, Nat.sub_zero, sdiff_empty]
    rw [mul_left_comm, coeff_X_pow_mul_of_le le_rfl]
    simp [etaSeries, constantCoeff_sourceSeries, jackNode]
  · simp only [h0, ↓reduceIte]
    have hv := D.mickler2026_face_components hG
    have hc := components_pos h0
    have hv0 : vertices G ≠ 0 := by omega
    have hw : weightSeries n β (vertices G) =
        X ^ (vertices G - 1) * (-C β) ^ (vertices G - 1) := by
      simp only [weightSeries, hv0, ↓reduceIte, etaSeries]
      rw [show -(C β * X) = X * -C β by ring, mul_pow]
    have hre : weightSeries n β (vertices G) * (∏ e ∈ G, boxSeries x z e) *
        (X ^ (n * n - G.card) * ∏ e ∈ univ \ G, (C (jackNode x z e) * sourceSeries x e.2)) =
        X ^ (vertices G - 1 + (n * n - G.card)) * ((-C β) ^ (vertices G - 1) *
          (∏ e ∈ G, boxSeries x z e) *
            ∏ e ∈ univ \ G, (C (jackNode x z e) * sourceSeries x e.2)) := by
      rw [hw, pow_add]
      ring
    rw [hre, coeff_X_pow_mul_of_le (by omega)]
    by_cases h1 : vertices G = G.card + 1
    · have hd : G.card + (n * n - G.card) = n * n := by omega
      simp only [h1, Nat.add_sub_cancel, hd, ↓reduceIte]
      simp [constantCoeff_boxSeries, constantCoeff_sourceSeries]
    · have hd : vertices G - 1 + (n * n - G.card) ≠ n * n := by omega
      simp only [hd, h1, ↓reduceIte]

/-- The image in the field of Laurent series. -/
abbrev toLaurent : K⟦X⟧ →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K

/-- The bounded sum over the Laurent series, for the rank-one data Xⱼ, Zᵢ and the weight Σₙ,
is the image of the sum of the cleared terms over the faces of any triangulation. -/
theorem bounded_eq_image (D : Triangulation n) (β : K) (x z : Fin n → K) :
    bounded (fun h => toLaurent (weightSeries n β h)) (fun j => toLaurent (sourceSeries x j))
        (fun i => toLaurent (sinkSeries z i)) =
      toLaurent (∑ G ∈ D.faces, faceSeries β x z G) := by
  rw [D.bounded_eq_faces, map_sum]
  refine sum_congr rfl fun G _ => ?_
  simp only [clearedFace, faceSeries, node, boxSeries, map_mul, map_prod, map_sub, map_one]

end JackDegeneration

open JackDegeneration PowerSeries in
/-- The cleared Jack face sum does not depend on the triangulation: J_D = J_{D'} for any two
triangulations D and D' of ∇ₙ in Lean's sense, at the rank-one hooks tᵢⱼ = zᵢ + xⱼ and for
every β. The proof takes the coefficient of ε^{n²} in the bounded sum, which does not depend on
the triangulation (`Triangulation.bounded_eq_faces`). -/
theorem Triangulation.jackFaceSum_eq (D D' : Triangulation n) (β : K) (x z : Fin n → K) :
    jackFaceSum D β (jackNode x z) = jackFaceSum D' β (jackNode x z) := by
  have h := HahnSeries.ofPowerSeries_injective
    ((bounded_eq_image D β x z).symm.trans (bounded_eq_image D' β x z))
  have hc := congrArg (coeff (n * n)) h
  simp only [map_sum] at hc
  rw [jackFaceSum, jackFaceSum, ← sum_congr rfl fun G hG => coeff_face D β x z hG,
    ← sum_congr rfl fun G hG => coeff_face D' β x z hG, hc]

open JackDegeneration PowerSeries in
/-- The Jack form of `thm:gwallsub`. Let tᵢⱼ = zᵢ + xⱼ and suppose t_b = 0 for a box b. Then for
every triangulation D of ∇ₙ in Lean's sense

  J_D = −β · ∏_{e ∈ W_b ∖ {b}} (tₑ − β) · ∏_{e ∉ W_b} tₑ,

with the lower Jack hooks t − β on the double star of b and the upper hooks elsewhere. No
other hook needs to be nonzero. The proof takes the coefficient of ε^{n²} in `cleared_wall` for
the rank-one data of the degeneration; this Jack form and its proof are ours. -/
theorem Triangulation.jack_wall_factorization (D : Triangulation n) (β : K) (x z : Fin n → K)
    {b : Box n} (hb : jackNode x z b = 0) :
    jackFaceSum D β (jackNode x z) =
      -β * (∏ e ∈ arms b, (jackNode x z e - β)) * ∏ e ∈ univ \ insert b (arms b),
        jackNode x z e := by
  have hf : ∀ h, toLaurent (weightSeries n β (2 + h)) =
      toLaurent (etaSeries β) * toLaurent (etaSeries β) ^ h := by
    intro h
    have h2 : 2 + h ≠ 0 := by omega
    simp only [weightSeries, h2, ↓reduceIte, show 2 + h - 1 = h + 1 by omega, pow_succ', map_mul,
      map_pow]
  have hnode :
      node (fun j => toLaurent (sourceSeries x j)) (fun i => toLaurent (sinkSeries z i)) b = 1 := by
    rw [node, ← map_mul, ← boxSeries, boxSeries_eq_one x z hb, map_one]
  have hw := cleared_wall (fun h => toLaurent (weightSeries n β h)) (toLaurent (etaSeries β))
    (toLaurent (etaSeries β)) hf hnode
  rw [bounded_eq_image D β x z] at hw
  have hR : ∑ G ∈ D.faces, faceSeries β x z G = etaSeries β * (∏ e ∈ arms b,
      (1 - (1 - etaSeries β) * boxSeries x z e)) *
        ∏ e ∈ univ \ insert b (arms b), (1 - boxSeries x z e) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hw]
    simp only [outside, node, boxSeries, map_mul, map_prod, map_sub, map_one]
  have hnb : b ∉ arms b := by simp [arms]
  have hcard : (insert b (arms b)).card ≤ n * n := card_boxes (n := n) ▸ card_le_univ _
  rw [card_insert_of_notMem hnb] at hcard
  have hRX : etaSeries β * (∏ e ∈ arms b, (1 - (1 - etaSeries β) * boxSeries x z e)) *
      ∏ e ∈ univ \ insert b (arms b), (1 - boxSeries x z e) =
      X ^ (n * n) * (-C β * (∏ e ∈ arms b, ((C (jackNode x z e - β) +
        C (β * z e.1) * X) * sourceSeries x e.2)) *
          ∏ e ∈ univ \ insert b (arms b), (C (jackNode x z e) * sourceSeries x e.2)) := by
    have hpow : (X : K⟦X⟧) ^ (n * n) =
        X * X ^ (arms b).card * X ^ (n * n - ((arms b).card + 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [prod_congr rfl fun e _ => one_sub_mul_boxSeries β x z e, prod_mul_distrib, prod_const,
      prod_outside, card_insert_of_notMem hnb, etaSeries, hpow]
    ring
  have hc := congrArg (coeff (n * n)) hR
  rw [hRX, coeff_X_pow_mul_of_le le_rfl, map_sum] at hc
  simp only [↓reduceIte] at hc
  rw [jackFaceSum, ← sum_congr rfl fun G hG => coeff_face D β x z hG, hc]
  simp [constantCoeff_sourceSeries]

/-- The coefficient of x^J_b in the Jack lattice factor 𝔤^J_n, as a function of the other
variables: the sum of ∏_{e ∈ G ∖ {b}} x^J_e over the faces G of D that contain b and satisfy
#V(G) = |G| + 1. The factor 𝔤^J_n has degree at most one in each variable. -/
def jackResidue (D : Triangulation n) (b : Box n) (β : K) (t : Box n → K) : K :=
  ∑ G ∈ D.faces with b ∈ G,
    if vertices G = G.card + 1 then ∏ e ∈ G.erase b, jackVariable β t e else 0

/-- Let t_b = 0 and tₑ ≠ 0 for every e ≠ b. Then J_D = −β · (∏_{e ≠ b} tₑ) times the
coefficient of x^J_b in 𝔤^J_n. The faces that miss b contribute nothing to J_D, because their
terms contain the factor t_b. -/
theorem jackFaceSum_eq_residue (D : Triangulation n) (β : K) {t : Box n → K} {b : Box n}
    (hb : t b = 0) (ht : ∀ e, e ≠ b → t e ≠ 0) :
    jackFaceSum D β t = -β * (∏ e ∈ univ.erase b, t e) * jackResidue D b β t := by
  rw [jackFaceSum, jackResidue, mul_sum,
    ← sum_filter_add_sum_filter_not D.faces (fun G => b ∈ G) (jackFaceTerm β t)]
  have h0 : ∑ G ∈ D.faces with b ∉ G, jackFaceTerm β t G = 0 := by
    refine sum_eq_zero fun G hG => ?_
    have hbG : b ∉ G := (mem_filter.mp hG).2
    have hp : ∏ e ∈ univ \ G, t e = 0 := prod_eq_zero (by simp [hbG]) hb
    have hp' : ∏ e, t e = 0 := prod_eq_zero (mem_univ b) hb
    unfold jackFaceTerm
    split_ifs <;> simp [hp, hp']
  rw [h0, add_zero]
  refine sum_congr rfl fun G hG => ?_
  have hbG : b ∈ G := (mem_filter.mp hG).2
  have hne : G ≠ ∅ := ne_empty_of_mem hbG
  unfold jackFaceTerm
  simp only [hne, ↓reduceIte]
  split_ifs with hv
  · have hs : G.erase b ⊆ univ.erase b := erase_subset_erase b (subset_univ G)
    have hd : univ.erase b \ G.erase b = univ \ G := by
      ext e
      simp
      grind
    have hz : ∏ e ∈ G.erase b, t e ≠ 0 :=
      prod_ne_zero_iff.mpr fun e he => ht e (mem_erase.mp he).1
    have hc : (G.erase b).card + 1 = G.card := card_erase_add_one hbG
    rw [← prod_sdiff hs, hd]
    simp only [jackVariable, prod_div_distrib, prod_const]
    rw [← hc, pow_succ]
    field_simp
  · simp

/-- The Jack form of `thm:wallfacttri` (wall factorization, with constant). Let tᵢⱼ = zᵢ + xⱼ,
β ≠ 0, t_b = 0 and tₑ ≠ 0 for every e ≠ b. Then for every triangulation D of ∇ₙ in Lean's sense,
the coefficient of x^J_b in 𝔤^J_n, evaluated at the variables of the other boxes, is

  ∏_{e ∈ W_b ∖ {b}} (1 + x^J_e).

The Macdonald form is `Triangulation.mickler2026_wall_factorization`, where the constant is η.
In the Jack lattice factor the weight η^{c(G) − 1} replaces η^{c(G)}, so the constant is 1. The
manuscript states only the lattice case. The proof divides `jack_wall_factorization` by
−β ∏_{e ≠ b} tₑ (`jackFaceSum_eq_residue`, `one_add_jackVariable`); this Jack form and its
proof are ours. -/
theorem Triangulation.jack_meszaros_wall_factorization (D : Triangulation n) {β : K}
    (hβ : β ≠ 0) (x z : Fin n → K) {b : Box n} (hb : jackNode x z b = 0)
    (ht : ∀ e, e ≠ b → jackNode x z e ≠ 0) :
    jackResidue D b β (jackNode x z) = ∏ e ∈ arms b, (1 + jackVariable β (jackNode x z) e) := by
  have hP : ∏ e ∈ univ.erase b, jackNode x z e ≠ 0 :=
    prod_ne_zero_iff.mpr fun e he => ht e (mem_erase.mp he).1
  have hz : ∏ e ∈ arms b, jackNode x z e ≠ 0 :=
    prod_ne_zero_iff.mpr fun e he => ht e (mem_filter.mp he).2.1
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hβ) hP)
  rw [← jackFaceSum_eq_residue D β hb ht, D.jack_wall_factorization β x z hb]
  have ha : arms b ⊆ univ.erase b :=
    fun e he => mem_erase.mpr ⟨(mem_filter.mp he).2.1, mem_univ _⟩
  have he : univ.erase b \ arms b = univ \ insert b (arms b) := by ext e; simp
  rw [← prod_sdiff ha, he, prod_congr rfl fun e he' =>
    one_add_jackVariable β (jackNode x z) (ht e (mem_filter.mp he').2.1), prod_div_distrib]
  field_simp

/-- A set of boxes meets at most 2n rows and columns: #V(G) ≤ n + n. -/
theorem vertices_le (G : Finset (Box n)) : vertices G ≤ n + n := by
  unfold vertices occupied
  exact add_le_add ((card_filter_le _ _).trans_eq (card_fin n))
    ((card_filter_le _ _).trans_eq (card_fin n))

/-- The sum Σ_G ∏_{e ∉ G} tₑ over the faces G of D with j boxes and #V(G) = |G| + 1, that is
with j boxes and one component. For j > 0 it is (−1)^j times the coefficient of β^j in J_D. -/
def jackTreeSum (D : Triangulation n) (t : Box n → K) (j : ℕ) : K :=
  ∑ G ∈ D.faces with vertices G = G.card + 1 ∧ G.card = j, ∏ e ∈ univ \ G, t e

open Polynomial in
/-- J_D as a polynomial in β: n ∏ₑ tₑ + Σ_{G ∈ D, c(G) = 1} (−1)^{|G|} (∏_{e ∉ G} tₑ) X^{|G|}. -/
def jackFacePolynomial (D : Triangulation n) (t : Box n → K) : K[X] :=
  C ((n : K) * ∏ e, t e) + ∑ G ∈ D.faces with vertices G = G.card + 1,
    C ((-1) ^ G.card * ∏ e ∈ univ \ G, t e) * X ^ G.card

open Polynomial in
/-- The value of the polynomial of J_D at β is J_D. -/
theorem eval_jackFacePolynomial (D : Triangulation n) (β : K) (t : Box n → K) :
    (jackFacePolynomial D t).eval β = jackFaceSum D β t := by
  have hsplit (G : Finset (Box n)) : jackFaceTerm β t G =
      (if G = ∅ then (n : K) * ∏ e, t e else 0) +
        (if vertices G = G.card + 1 then (-β) ^ G.card * ∏ e ∈ univ \ G, t e else 0) := by
    unfold jackFaceTerm
    by_cases h0 : G = ∅
    · subst h0
      simp [vertices_empty]
    · simp [h0]
  rw [jackFaceSum, sum_congr rfl fun G _ => hsplit G, sum_add_distrib]
  simp only [sum_ite_eq', D.empty_mem, ↓reduceIte, jackFacePolynomial, eval_add, eval_C,
    eval_finsetSum, sum_filter]
  congr 1
  refine sum_congr rfl fun G _ => ?_
  split_ifs
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [neg_pow β]
    ring
  · simp

open Polynomial in
/-- For j > 0, the coefficient of X^j in the polynomial of J_D is (−1)^j times the tree sum
with j boxes. -/
theorem coeff_jackFacePolynomial (D : Triangulation n) (t : Box n → K) {j : ℕ} (hj : j ≠ 0) :
    (jackFacePolynomial D t).coeff j = (-1) ^ j * jackTreeSum D t j := by
  simp only [jackFacePolynomial, coeff_add, coeff_C, hj, ↓reduceIte, zero_add, finsetSum_coeff,
    coeff_C_mul_X_pow, jackTreeSum, mul_sum]
  rw [sum_ite, sum_const_zero, add_zero, filter_filter]
  refine sum_congr ?_ fun G hG => ?_
  · ext G
    simp [eq_comm]
  · rw [(mem_filter.mp hG).2.2]

/-- Over an infinite field, each coefficient of J_D as a polynomial in β is the same for every
triangulation: for every j and any two triangulations D and D', the sum Σ_G ∏_{e ∉ G} tₑ over
the faces with j boxes and one component is the same, at the rank-one hooks tᵢⱼ = zᵢ + xⱼ. The
proof compares the polynomials of J_D and J_{D'}, which agree at every β
(`Triangulation.jackFaceSum_eq`). -/
theorem Triangulation.jackTreeSum_eq [Infinite K] (D D' : Triangulation n) (x z : Fin n → K)
    (j : ℕ) : jackTreeSum D (jackNode x z) j = jackTreeSum D' (jackNode x z) j := by
  by_cases hj : j = 0
  · subst hj
    have h0 (E : Triangulation n) : jackTreeSum E (jackNode x z) 0 = 0 :=
      sum_eq_zero fun G hG => by
        obtain ⟨-, hv, hc⟩ := mem_filter.mp hG
        rw [card_eq_zero.mp hc] at hv
        simp [vertices_empty] at hv
    rw [h0 D, h0 D']
  · have hp : jackFacePolynomial D (jackNode x z) = jackFacePolynomial D' (jackNode x z) :=
      Polynomial.funext fun β => by
        rw [eval_jackFacePolynomial, eval_jackFacePolynomial, D.jackFaceSum_eq D' β x z]
    have hc := congrArg (fun p => Polynomial.coeff p j) hp
    simp only [coeff_jackFacePolynomial D _ hj, coeff_jackFacePolynomial D' _ hj] at hc
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc

/-- The volume sum φₙ^D := Σ_G ∏_{e ∈ G} x^J_e over the faces G of D with 2n − 1 boxes. For
n > 0 these faces are the maximal faces, whose graphs are spanning trees of K_{n,n}
(`card_eq_two_mul_sub_one`). For a triangulation, every cell of `thm:volume` has weight
s_F = 1, and φₙ^D is the right side of that theorem. -/
def jackVolumeSum (D : Triangulation n) (β : K) (t : Box n → K) : K :=
  ∑ G ∈ D.faces with G.card = 2 * n - 1, ∏ e ∈ G, jackVariable β t e

/-- For n > 0, a face of D with 2n − 1 boxes meets all 2n rows and columns and has one
component: #V(G) = |G| + 1. -/
theorem Triangulation.vertices_of_card (D : Triangulation n) (hn : 0 < n) {G : Finset (Box n)}
    (hG : G ∈ D.faces) (hc : G.card = 2 * n - 1) : vertices G = G.card + 1 := by
  have hv := D.mickler2026_face_components hG
  have hne : G ≠ ∅ := by
    rintro rfl
    simp at hc
    omega
  have hp := JackDegeneration.components_pos hne
  have hle := vertices_le G
  omega

/-- For n > 0 and tₑ ≠ 0 for every box, φₙ^D = (−β)^{2n−1} / (∏ₑ tₑ) times the tree sum with
2n − 1 boxes. -/
theorem jackVolumeSum_eq_treeSum (D : Triangulation n) (hn : 0 < n) (β : K) {t : Box n → K}
    (ht : ∀ e, t e ≠ 0) :
    jackVolumeSum D β t = (-β) ^ (2 * n - 1) / (∏ e, t e) * jackTreeSum D t (2 * n - 1) := by
  have hf : D.faces.filter (fun G => G.card = 2 * n - 1) =
      D.faces.filter (fun G => vertices G = G.card + 1 ∧ G.card = 2 * n - 1) := by
    ext G
    simp only [mem_filter]
    constructor
    · rintro ⟨hG, hc⟩
      exact ⟨hG, D.vertices_of_card hn hG hc, hc⟩
    · rintro ⟨hG, -, hc⟩
      exact ⟨hG, hc⟩
  have hT : ∏ e, t e ≠ 0 := prod_ne_zero_iff.mpr fun e _ => ht e
  rw [jackVolumeSum, jackTreeSum, hf, mul_sum]
  refine sum_congr rfl fun G hG => ?_
  have hc : G.card = 2 * n - 1 := (mem_filter.mp hG).2.2
  have hz : ∏ e ∈ G, t e ≠ 0 := prod_ne_zero_iff.mpr fun e _ => ht e
  simp only [jackVariable, prod_div_distrib, prod_const, hc]
  rw [← prod_sdiff (subset_univ G)] at hT ⊢
  have hU : ∏ e ∈ univ \ G, t e ≠ 0 := (mul_ne_zero_iff.mp hT).1
  field_simp

/-- Over an infinite field, the volume sum φₙ^D is the same for every triangulation D, at the
rank-one hooks tᵢⱼ = zᵢ + xⱼ with every tₑ nonzero. The manuscript obtains φₙ as an integral of
the kernel (`thm:volume`), which does not depend on the subdivision; for real hooks tₑ > 0
this is `Triangulation.mickler2026_volume_expansion`. The statement here is deduced from
`Triangulation.jackTreeSum_eq` and does not use the integral. -/
theorem Triangulation.jackVolumeSum_eq [Infinite K] (D D' : Triangulation n) (β : K)
    (x z : Fin n → K) (ht : ∀ e, jackNode x z e ≠ 0) :
    jackVolumeSum D β (jackNode x z) = jackVolumeSum D' β (jackNode x z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf (E : Triangulation 0) : E.faces = {∅} := by
      ext G
      have hG : G = ∅ := eq_empty_of_forall_notMem fun e _ => e.1.elim0
      simp [hG, E.empty_mem]
    simp only [jackVolumeSum, hf]
  · rw [jackVolumeSum_eq_treeSum D hn β ht, jackVolumeSum_eq_treeSum D' hn β ht,
      D.jackTreeSum_eq D' x z]

end MacdonaldFlow.Hook
