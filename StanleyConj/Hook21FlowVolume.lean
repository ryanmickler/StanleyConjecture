import StanleyConj.Hook21FlowJack
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The volume theorem for a triangulation of ∇ₙ

Notation is as in `Hook21FlowTriangulation`, `Hook21FlowForest` and `Hook21FlowJack`. The cone
∇ₙ ⊆ ℝⁿ × ℝⁿ is spanned by the roots pᵢⱼ = (eᵢ, eⱼ), and its linear span is the hyperplane
H := {(r,c) : Σᵢ rᵢ = Σⱼ cⱼ} of dimension 2n − 1. For a set G of boxes, the root matrix of G
sends v ∈ ℝ^G to Σ_{e ∈ G} vₑ pₑ (`rootMap`). For x, z ∈ ℝⁿ put tᵢⱼ := zᵢ + xⱼ (`jackNode`) and
ξ(r,c) := Σᵢ zᵢ rᵢ + Σⱼ xⱼ cⱼ (`hookForm`), so that ξ(pᵢⱼ) = tᵢⱼ. The open cell of a face G is
the image of the open positive orthant of ℝ^G under the root matrix of G (`openCell`).

## Main results

* `Triangulation.integral_of_boundary`: the faces of a triangulation D are unimodular. A real
  table that vanishes outside a face of D and has integral margins is integral.
* `hookVolume`, `doubleStar_lattice` and `hookVolume_cube`: the normalized volume on H is the
  image of Lebesgue measure under the root matrix of the double star at (0,0). This root
  matrix maps ℤ^{2n−1} onto the lattice ℤ²ⁿ ∩ H, and the image of the unit cube has volume one.
* `Triangulation.map_rootMap_eq`: for n > 0, the root matrix of every face of D with 2n − 1
  boxes sends Lebesgue measure to the normalized volume.
* `Triangulation.mickler2026_open_cell_integral` (`lem:evalvol`): for such a face T and t > 0,
  the integral of e^{−ξ} over the open cell of T is ∏_{e ∈ T} 1/tₑ.
  `Triangulation.hookVolume_openCell`: the open cell of a smaller face has volume zero.
* `Triangulation.hookCone_eq` and `Triangulation.openCell_pairwiseDisjoint`: ∇ₙ is the disjoint
  union of the open cells of the faces of D.
* `Triangulation.mickler2026_cone_integral` and `Triangulation.mickler2026_volume_expansion`
  (`thm:volume`): for n > 0 and t > 0,
  (−β)^{2n−1} ∫_{∇ₙ} e^{−ξ} = Σ_T ∏_{e ∈ T} (−β/tₑ), the sum over the faces T of D with
  2n − 1 boxes. The right side is `jackVolumeSum`.

The left side of `Triangulation.mickler2026_volume_expansion` does not involve D. This gives a
second proof, for real t > 0, that the Jack volume sum does not depend on the triangulation.
`Triangulation.jackVolumeSum_eq` proves this over any infinite field from the bounded face sum.

## Relation to the manuscript

The manuscript integrates a signed subdivision of ∇ₙ into cells (F,D) with signs s_F. A
triangulation is the case in which every sign is 1, and only this case is formalized. The
manuscript's kernel is k(x,z) = e^{−ξ(z)} for t of tropical rank one (`lem:chartindep`).
`hookForm_rootMap` is the computation behind the "if" direction of that lemma,
ξ(Σ vₑ pₑ) = Σ vₑ tₑ, and Lean does not state the converse. The manuscript proves `lem:evalvol`
from unimodularity and the coordinates z = Σ aₑ pₑ with dz = ∏ daₑ. Lean proves this change of
variables (`Triangulation.map_rootMap_eq`) from the unimodularity of the faces of D and of the
double star: the two coordinate systems differ by an integral matrix with integral inverse,
whose determinant is ±1 (`map_volume_eq_of_integral`). The manuscript normalizes Lebesgue
measure on span ∇ₙ so that a fundamental domain of ℤ²ⁿ ∩ span ∇ₙ has volume one. Lean defines
the normalized volume through the double star, and `doubleStar_lattice` with `hookVolume_cube`
relate it to the lattice. The manuscript computes the double star coordinates explicitly
(`lem:splitting`); Lean obtains their integrality from the corner chart (`corner_chart`).

Unimodularity is the signed form of Lemma 3.3 of Kálmán and Postnikov, *Root polytopes, Tutte
polynomials, and a duality theorem for bipartite graphs*, Proc. Lond. Math. Soc. 114 (2017), in
the numbering of arXiv:1602.04449v1. Their lemma describes the lattice points of a dilated
simplex spanned by vertices of Q_G as the combinations of its vertices with nonnegative integer
coefficients. In their §3 the maximal simplices of Q_G correspond to the spanning trees of G and
all have the same volume. `Triangulation.map_rootMap_eq` is the corresponding statement for the
cones over the faces of D with 2n − 1 boxes.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`), §"Kernels",
§"The two kernels" and §"The volume master integral": `def:chartkernel`, `lem:chartindep`,
`def:doublestar`, `lem:splitting`, `def:kernel`, `lem:evalvol`, `def:volmaster` and
`thm:volume`. The Lean statements and proofs are ours.
-/

noncomputable section
open Finset MeasureTheory EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-! ### Unimodularity -/

/-- A real vector v is integral when every coordinate of v is an integer. -/
def IsIntegralVector {ι : Type} (v : ι → ℝ) : Prop := ∀ i, ∃ k : ℤ, v i = k

/-- Unimodularity of the faces of D. Let G be a face of D and let t be a real table, of any
sign, that vanishes outside G and has integral margins ∂t. Then t is integral. Adding a large
integer N on G gives a table that is positive exactly on G and has integral margins.
`integral_subtable` gives an integral table on a subface with the same margins, and uniqueness
in D identifies the two, so the shifted table is integral. This is the signed form of Lemma 3.3
of Kálmán and Postnikov (arXiv:1602.04449v1). The proof is ours. -/
theorem Triangulation.integral_of_boundary (D : Triangulation n) {G : Finset (Box n)}
    (hG : G ∈ D.faces) (t : Box n → ℝ) (ht : ∀ e, e ∉ G → t e = 0) (m : Margins n)
    (hm : boundary t = realPair m) : IsIntegralVector t := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ e, |t e| < N := by
    refine ⟨⌈∑ e, |t e|⌉₊ + 1, fun e => ?_⟩
    have h1 : |t e| ≤ ∑ e, |t e| :=
      single_le_sum (f := fun e => |t e|) (fun e _ => abs_nonneg _) (mem_univ e)
    have h2 := Nat.le_ceil (∑ e, |t e|)
    push_cast
    linarith
  let t' : Box n → ℝ := t + (N : ℝ) • intVec (bits G)
  have hval (e : Box n) : t' e = t e + if e ∈ G then (N : ℝ) else 0 := by
    by_cases h : e ∈ G <;> simp [t', intVec, bits, h]
  have hpos (e : Box n) (h : e ∈ G) : 0 < t' e := by
    simp only [hval, h, ↓reduceIte]
    have := (abs_lt.mp (hN e)).1
    linarith
  have hnn (e : Box n) : 0 ≤ t' e := by
    by_cases h : e ∈ G
    · exact (hpos e h).le
    · simp only [hval, h, ↓reduceIte, ht e h, add_zero, le_refl]
  have hsupp : support t' = G := by
    ext e
    rw [mem_support]
    by_cases h : e ∈ G
    · simp [h, hpos e h]
    · simp [h, hval, ht e h]
  let m' : Margins n := m + (N : ℤ) • boundary (bits G)
  have hb' : boundary t' = realPair m' := by
    have h1 : boundary t' = boundary t + (N : ℝ) • boundary (intVec (bits G)) := by
      rw [show t' = t + (N : ℝ) • intVec (bits G) from rfl, boundary_add, boundary_smul]
    rw [h1, hm, boundary_cast]
    ext i <;> simp [m', realPair, intVec]
  have hm' : InCone m' := (realPair_inCone m').mp (hb' ▸ boundary_inCone hnn)
  obtain ⟨s, hs, hsub, hbs⟩ := integral_subtable hm' t' hnn hb'
  obtain ⟨u, -, uniq⟩ := D.partition _ ((realPair_inCone m').mpr hm')
  have hface : support (intVec s) ∈ D.faces := by
    refine D.subface ?_ hG
    intro e he
    have : e ∈ support s := by simpa [support, intVec] using he
    exact hsupp ▸ hsub this
  have h1 := uniq (intVec s) ⟨fun e => by simpa [intVec] using hs e, hface,
    by rw [boundary_cast, hbs]⟩
  have h2 := uniq t' ⟨hnn, hsupp ▸ hG, hb'⟩
  intro e
  refine ⟨s e - if e ∈ G then (N : ℤ) else 0, ?_⟩
  have h3 : t' e = s e := by
    have := congrFun (h1.trans h2.symm) e
    simpa [intVec] using this.symm
  rw [hval] at h3
  push_cast
  split_ifs at h3 ⊢ <;> linarith

/-- Let A be a linear equivalence from ℝ^ι to ℝ^κ such that A and A⁻¹ map integral vectors to
integral vectors. Then A preserves Lebesgue measure. After a relabelling of the coordinates of
ℝ^κ by ι, the matrix of A and the matrix of A⁻¹ are integral, so the determinant of A is ±1. -/
theorem map_volume_eq_of_integral {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (hA : ∀ v, IsIntegralVector v → IsIntegralVector (A v))
    (hA' : ∀ v, IsIntegralVector v → IsIntegralVector (A.symm v)) :
    Measure.map A volume = volume := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    simpa using A.finrank_eq
  let σ : ι ≃ κ := Fintype.equivOfCardEq hcard
  let P : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) σ.symm
  have hPm : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ.symm
  have hPi (v : κ → ℝ) (hv : IsIntegralVector v) : IsIntegralVector (P v) := by
    intro i
    obtain ⟨k, hk⟩ := hv (σ i)
    exact ⟨k, by simp [P, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft', hk]⟩
  have hPi' (v : ι → ℝ) (hv : IsIntegralVector v) : IsIntegralVector (P.symm v) := by
    intro j
    obtain ⟨k, hk⟩ := hv (σ.symm j)
    exact ⟨k, by simp [P, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft', hk]⟩
  let B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := A.trans P
  have hB (v : ι → ℝ) (hv : IsIntegralVector v) : IsIntegralVector (B v) := hPi _ (hA v hv)
  have hB' (v : ι → ℝ) (hv : IsIntegralVector v) : IsIntegralVector (B.symm v) := hA' _ (hPi' v hv)
  have hsingle (j : ι) : IsIntegralVector (Pi.single j (1 : ℝ) : ι → ℝ) := by
    intro i
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  choose N hN using fun i j => hB _ (hsingle j) i
  choose N' hN' using fun i j => hB' _ (hsingle j) i
  have hM : LinearMap.toMatrix' (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
      (Matrix.of N).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, hN]
  have hM' : LinearMap.toMatrix' (B.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
      (Matrix.of N').map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, hN']
  have hdet : LinearMap.det (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) *
      LinearMap.det (B.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = 1 := by
    rw [← LinearMap.det_comp]
    simp
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', hM, hM', ← Int.cast_det,
    ← Int.cast_det] at hdet
  have hint : (Matrix.of N).det * (Matrix.of N').det = 1 := by exact_mod_cast hdet
  have habs : |LinearMap.det (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| = 1 := by
    rw [← LinearMap.det_toMatrix', hM, ← Int.cast_det]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hint with h | h <;> simp [h]
  have hne : LinearMap.det (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) ≠ 0 := by
    intro h
    rw [h, abs_zero] at habs
    exact zero_ne_one habs
  have hBm : Measure.map B volume = volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ι → ℝ)))
      hne
    rw [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have hBmeas : Measurable B :=
    (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).continuous_of_finiteDimensional.measurable
  have hPsm : Measurable P.symm :=
    (P.symm : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)).continuous_of_finiteDimensional.measurable
  have hPs : Measure.map P.symm (volume : Measure (ι → ℝ)) = volume := by
    conv_lhs => rw [← hPm.map_eq]
    rw [Measure.map_map hPsm hPm.measurable]
    have : (P.symm ∘ P : (κ → ℝ) → (κ → ℝ)) = id := by
      funext v
      simp
    rw [this, Measure.map_id]
  have hAB : Measure.map A volume = Measure.map P.symm (Measure.map B volume) := by
    rw [Measure.map_map hPsm hBmeas]
    congr 1
    funext v
    simp [B]
  rw [hAB, hBm, hPs]

/-! ### The normalized measure on the span of ∇ₙ -/

/-- The double star at (0,0): the boxes in the row or the column of index 0. For n > 0 it is
the window at (0,0) together with (0,0). -/
def doubleStar (n : ℕ) : Finset (Box n) := univ.filter fun e => e.1.val = 0 ∨ e.2.val = 0

/-- For n > 0 the double star at (0,0) is a face of some triangulation of ∇ₙ: the corner chart
at (0,0) (`corner_chart`). -/
theorem exists_doubleStar_face (hn : 0 < n) : ∃ D : Triangulation n, doubleStar n ∈ D.faces := by
  obtain ⟨D, hD⟩ := corner_chart ((⟨0, hn⟩, ⟨0, hn⟩) : Box n)
  refine ⟨D, (hD _ ?_).mpr ?_⟩
  · simp [doubleStar]
  · intro e he
    obtain ⟨hne, he⟩ := mem_erase.mp he
    simp only [doubleStar, mem_filter, mem_univ, true_and] at he
    simp only [arms, mem_filter, mem_univ, true_and]
    refine ⟨hne, ?_⟩
    rcases he with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

/-- For n > 0 the double star at (0,0) has 2n − 1 boxes. -/
theorem card_doubleStar (hn : 0 < n) : (doubleStar n).card = 2 * n - 1 := by
  have h : doubleStar n =
      ({(⟨0, hn⟩ : Fin n)} ×ˢ univ) ∪ ((univ.erase ⟨0, hn⟩) ×ˢ {⟨0, hn⟩}) := by
    ext ⟨i, j⟩
    simp only [doubleStar, mem_filter, mem_univ, true_and, mem_union, mem_product,
      mem_singleton, mem_erase, and_true, ne_eq, Fin.ext_iff]
    tauto
  rw [h, card_union_of_disjoint, card_product, card_product, card_singleton,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · omega
  · rw [disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_product, mem_singleton, mem_erase] at h1 h2
    exact h2.1.1 h1.1

/-- The linear functional (r,c) ↦ Σᵢ rᵢ − Σⱼ cⱼ. Its kernel is the hyperplane spanned by ∇ₙ. -/
def balance (n : ℕ) : Pair n ℝ →ₗ[ℝ] ℝ where
  toFun m := ∑ i, m.1 i - ∑ j, m.2 j
  map_add' m m' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' a m := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sum,
      RingHom.id_apply]
    ring

/-- Every root pᵢⱼ lies in the kernel of the balance functional, so the range of the root
matrix of any set of boxes is contained in that kernel. -/
theorem range_rootMap_le (G : Finset (Box n)) :
    LinearMap.range (rootMap G) ≤ LinearMap.ker (balance n) := by
  rintro _ ⟨v, rfl⟩
  change ∑ i, (boundary (extendTable v)).1 i - ∑ j, (boundary (extendTable v)).2 j = 0
  simp only [boundary]
  rw [sum_comm, sub_self]

/-- For n > 0 the kernel of the balance functional has dimension 2n − 1. -/
theorem finrank_ker_balance (hn : 0 < n) :
    Module.finrank ℝ (LinearMap.ker (balance n)) = 2 * n - 1 := by
  have hsurj : Function.Surjective (balance n) := by
    intro a
    refine ⟨a • (Pi.single (⟨0, hn⟩ : Fin n) 1, 0), ?_⟩
    simp [balance, Pi.single_apply]
  have h := LinearMap.finrank_range_add_finrank_ker (balance n)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_prod, Module.finrank_fin_fun] at h
  omega

/-- If the root matrix of G is injective, its range has dimension |G|. -/
theorem finrank_range_rootMap {G : Finset (Box n)} (h : Function.Injective (rootMap G)) :
    Module.finrank ℝ (LinearMap.range (rootMap G)) = G.card := by
  rw [LinearMap.finrank_range_of_inj h, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- For n > 0 a face of a triangulation has at most 2n − 1 boxes, since its root matrix is
injective with range in the hyperplane ker(balance). -/
theorem Triangulation.card_le (D : Triangulation n) (hn : 0 < n) {G : Finset (Box n)}
    (hG : G ∈ D.faces) : G.card ≤ 2 * n - 1 := by
  rw [← finrank_range_rootMap (D.rootMap_injective hG), ← finrank_ker_balance hn]
  exact Submodule.finrank_mono (range_rootMap_le G)

/-- For n > 0 the range of the root matrix of a face with 2n − 1 boxes is the hyperplane
ker(balance). -/
theorem Triangulation.range_rootMap_eq (D : Triangulation n) (hn : 0 < n) {T : Finset (Box n)}
    (hT : T ∈ D.faces) (hc : T.card = 2 * n - 1) :
    LinearMap.range (rootMap T) = LinearMap.ker (balance n) :=
  Submodule.eq_of_le_of_finrank_eq (range_rootMap_le T)
    (by rw [finrank_range_rootMap (D.rootMap_injective hT), hc, finrank_ker_balance hn])

/-- The root matrix maps integral vectors to integral pairs. -/
theorem rootMap_integral {G : Finset (Box n)} {v : G → ℝ} (hv : IsIntegralVector v) :
    ∃ m : Margins n, rootMap G v = realPair m := by
  choose k hk using hv
  refine ⟨boundary fun e => if h : e ∈ G then k ⟨e, h⟩ else 0, ?_⟩
  rw [← boundary_cast]
  change boundary (extendTable v) = _
  congr 1
  funext e
  by_cases h : e ∈ G <;> simp [extendTable, intVec, h, hk]

/-- If G is a face of D and the root matrix of G sends v to an integral pair, then v is
integral (`Triangulation.integral_of_boundary`). -/
theorem Triangulation.integral_of_rootMap (D : Triangulation n) {G : Finset (Box n)}
    (hG : G ∈ D.faces) {v : G → ℝ} {m : Margins n} (h : rootMap G v = realPair m) :
    IsIntegralVector v := by
  have ht := D.integral_of_boundary hG (extendTable v)
    (fun e he => by simp [extendTable, he]) m h
  intro e
  obtain ⟨k, hk⟩ := ht e.val
  exact ⟨k, by simpa [extendTable, e.property] using hk⟩

/-- The root matrix of the double star is a lattice chart of the hyperplane. Let n > 0 and let
(r,c) be an integral pair with Σᵢ rᵢ = Σⱼ cⱼ. Then (r,c) is the image of an integral vector
under the root matrix of the double star, and every vector with image (r,c) is integral. -/
theorem doubleStar_lattice (hn : 0 < n) (m : Margins n) (hm : ∑ i, m.1 i = ∑ j, m.2 j) :
    (∃ v, IsIntegralVector v ∧ rootMap (doubleStar n) v = realPair m) ∧
      ∀ v, rootMap (doubleStar n) v = realPair m → IsIntegralVector v := by
  obtain ⟨D, hD⟩ := exists_doubleStar_face hn
  have hmem : realPair m ∈ LinearMap.range (rootMap (doubleStar n)) := by
    rw [D.range_rootMap_eq hn hD (card_doubleStar hn)]
    change ∑ i, (realPair m).1 i - ∑ j, (realPair m).2 j = 0
    simp only [realPair, intVec, ← Int.cast_sum, hm, sub_self]
  obtain ⟨v, hv⟩ := hmem
  exact ⟨⟨v, D.integral_of_rootMap hD hv, hv⟩, fun w hw => D.integral_of_rootMap hD hw⟩

/-- The normalized volume on the hyperplane spanned by ∇ₙ: the image of Lebesgue measure on
ℝ^{doubleStar} under the root matrix of the double star. By `doubleStar_lattice` it gives
volume 1 to a fundamental domain of the lattice ℤ²ⁿ ∩ ker(balance), which is the normalization
of the manuscript. By `Triangulation.map_rootMap_eq` the root matrix of every face with 2n − 1
boxes of every triangulation gives the same measure. -/
def hookVolume (n : ℕ) : Measure (Pair n ℝ) :=
  Measure.map (rootMap (doubleStar n)) volume

/-- The root matrix of a face is a measurable embedding. -/
theorem Triangulation.measurableEmbedding_rootMap (D : Triangulation n) {G : Finset (Box n)}
    (hG : G ∈ D.faces) : MeasurableEmbedding (rootMap G) :=
  (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (D.rootMap_injective hG))).measurableEmbedding

/-- For n > 0 the image of the unit cube [0,1)^{doubleStar} under the root matrix of the double
star has normalized volume one. By `doubleStar_lattice` this image is a fundamental domain of
the lattice ℤ²ⁿ ∩ ker(balance); Lean does not state the fundamental-domain property. -/
theorem hookVolume_cube (hn : 0 < n) :
    hookVolume n (rootMap (doubleStar n) '' Set.univ.pi fun _ => Set.Ico 0 1) = 1 := by
  obtain ⟨D₀, hD₀⟩ := exists_doubleStar_face hn
  rw [hookVolume, (D₀.measurableEmbedding_rootMap hD₀).map_apply,
    Set.preimage_image_eq _ (D₀.rootMap_injective hD₀), volume_pi_pi]
  simp [Real.volume_Ico]

/-- A linear map between finite-dimensional real spaces is measurable. -/
theorem measurable_linearMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (f : E →ₗ[ℝ] F) : Measurable f :=
  f.continuous_of_finiteDimensional.measurable

/-- Let T be a face of D with 2n − 1 boxes, n > 0. The root matrix of T sends Lebesgue measure
on ℝ^T to the normalized volume. Both T and the double star have root matrices with range the
hyperplane, so they differ by a linear equivalence A of coordinate spaces. Unimodularity of T
and of the double star makes A and A⁻¹ integral, so A preserves Lebesgue measure
(`map_volume_eq_of_integral`). This is the unimodularity statement behind `lem:evalvol`; the
proof is ours. -/
theorem Triangulation.map_rootMap_eq (D : Triangulation n) (hn : 0 < n) {T : Finset (Box n)}
    (hT : T ∈ D.faces) (hc : T.card = 2 * n - 1) :
    Measure.map (rootMap T) volume = hookVolume n := by
  obtain ⟨D₀, hD₀⟩ := exists_doubleStar_face hn
  have hinj := D.rootMap_injective hT
  have hinj₀ := D₀.rootMap_injective hD₀
  have hr : LinearMap.range (rootMap T) = LinearMap.range (rootMap (doubleStar n)) :=
    (D.range_rootMap_eq hn hT hc).trans (D₀.range_rootMap_eq hn hD₀ (card_doubleStar hn)).symm
  let A : (T → ℝ) ≃ₗ[ℝ] (doubleStar n → ℝ) :=
    (LinearEquiv.ofInjective _ hinj).trans
      ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective _ hinj₀).symm)
  have hA (v : T → ℝ) : rootMap (doubleStar n) (A v) = rootMap T v := by
    have h1 : LinearEquiv.ofInjective _ hinj₀ (A v) =
        LinearEquiv.ofEq _ _ hr (LinearEquiv.ofInjective _ hinj v) := by
      simp [A]
    have h2 := congrArg Subtype.val h1
    simpa [LinearEquiv.ofInjective_apply] using h2
  have hAi (v : T → ℝ) (hv : IsIntegralVector v) : IsIntegralVector (A v) := by
    obtain ⟨m, hm⟩ := rootMap_integral hv
    exact D₀.integral_of_rootMap hD₀ ((hA v).trans hm)
  have hAi' (w : doubleStar n → ℝ) (hw : IsIntegralVector w) : IsIntegralVector (A.symm w) := by
    obtain ⟨m, hm⟩ := rootMap_integral hw
    refine D.integral_of_rootMap hT (m := m) ?_
    rw [← hA, LinearEquiv.apply_symm_apply, hm]
  have hcomp : (rootMap T : (T → ℝ) → Pair n ℝ) = rootMap (doubleStar n) ∘ A := by
    funext v
    exact (hA v).symm
  have hAm : Measurable (A : (T → ℝ) → (doubleStar n → ℝ)) :=
    measurable_linearMap (A : (T → ℝ) →ₗ[ℝ] (doubleStar n → ℝ))
  rw [hcomp, ← Measure.map_map (measurable_linearMap _) hAm,
    map_volume_eq_of_integral A hAi hAi']
  rfl

/-! ### The open cells and the integral over a cell -/

/-- The open cell of G: the image of the open positive orthant of ℝ^G under the root matrix
of G. For a face G of D it is the relative interior of the cone over the roots of G. -/
def openCell (G : Finset (Box n)) : Set (Pair n ℝ) :=
  rootMap G '' Set.univ.pi fun _ => Set.Ioi 0

/-- The linear form ξ(r,c) := Σᵢ zᵢ rᵢ + Σⱼ xⱼ cⱼ on ℝⁿ × ℝⁿ. It takes the value
tᵢⱼ = zᵢ + xⱼ (`jackNode`) on the root pᵢⱼ. -/
def hookForm (x z : Fin n → ℝ) (m : Pair n ℝ) : ℝ := ∑ i, z i * m.1 i + ∑ j, x j * m.2 j

/-- ξ(Σ_{e ∈ G} vₑ pₑ) = Σ_{e ∈ G} vₑ tₑ. -/
theorem hookForm_rootMap (x z : Fin n → ℝ) {G : Finset (Box n)} (v : G → ℝ) :
    hookForm x z (rootMap G v) = ∑ e : G, v e * jackNode x z e := by
  change hookForm x z (boundary (extendTable v)) = _
  have h1 : hookForm x z (boundary (extendTable v)) =
      ∑ e : Box n, extendTable v e * jackNode x z e := by
    simp only [hookForm, boundary, jackNode, mul_sum, Fintype.sum_prod_type, mul_add,
      sum_add_distrib]
    rw [sum_comm (f := fun j i => x j * extendTable v (i, j))]
    congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1, ← sum_subset (subset_univ G), ← sum_coe_sort G]
  · exact sum_congr rfl fun e _ => by simp [extendTable, e.property]
  · intro e _ he
    simp [extendTable, he]

/-- ∫_{(0,∞)} e^{−a y} dy = 1/a for a > 0. -/
theorem integral_exp_neg_Ioi_zero_mul {a : ℝ} (ha : 0 < a) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-a * y) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha) 0, mul_zero, Real.exp_zero, neg_div_neg_eq,
    one_div]

/-- For a set G of boxes and v ∈ ℝ^G, e^{−ξ(Σ vₑ pₑ)} = ∏_{e ∈ G} e^{−tₑ vₑ}. -/
theorem exp_hookForm_rootMap (x z : Fin n → ℝ) {G : Finset (Box n)} (v : G → ℝ) :
    Real.exp (-hookForm x z (rootMap G v)) = ∏ e : G, Real.exp (-jackNode x z e * v e) := by
  rw [hookForm_rootMap, ← neg_neg (∑ e : G, _), neg_neg, ← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun e _ => by ring_nf

/-- Mickler's `lem:evalvol` for a face of a triangulation. Let n > 0, let T be a face of D
with 2n − 1 boxes, and let tᵢⱼ := zᵢ + xⱼ be positive. Then the integral of e^{−ξ} over the
open cell of T for the normalized volume is ∏_{e ∈ T} 1/tₑ. The change of variables
`Triangulation.map_rootMap_eq` turns the integral into a product of the integrals
∫_{(0,∞)} e^{−tₑ a} da = 1/tₑ. -/
theorem Triangulation.mickler2026_open_cell_integral (D : Triangulation n) (hn : 0 < n)
    {T : Finset (Box n)} (hT : T ∈ D.faces) (hc : T.card = 2 * n - 1) (x z : Fin n → ℝ)
    (ht : ∀ e, 0 < jackNode x z e) :
    ∫ m in openCell T, Real.exp (-hookForm x z m) ∂hookVolume n =
      ∏ e ∈ T, (jackNode x z e)⁻¹ := by
  rw [← D.map_rootMap_eq hn hT hc, (D.measurableEmbedding_rootMap hT).setIntegral_map,
    openCell, Set.preimage_image_eq _ (D.rootMap_injective hT), volume_pi, Measure.restrict_pi_pi]
  simp_rw [exp_hookForm_rootMap]
  rw [integral_fintype_prod_eq_prod (fun (e : T) y => Real.exp (-jackNode x z e * y)),
    ← prod_coe_sort T]
  exact prod_congr rfl fun e _ => integral_exp_neg_Ioi_zero_mul (ht e)

/-- For n > 0 and t > 0, e^{−ξ} is integrable on the open cell of a face of D with 2n − 1
boxes for the normalized volume. -/
theorem Triangulation.integrableOn_openCell (D : Triangulation n) (hn : 0 < n)
    {T : Finset (Box n)} (hT : T ∈ D.faces) (hc : T.card = 2 * n - 1) (x z : Fin n → ℝ)
    (ht : ∀ e, 0 < jackNode x z e) :
    IntegrableOn (fun m => Real.exp (-hookForm x z m)) (openCell T) (hookVolume n) := by
  rw [← D.map_rootMap_eq hn hT hc, (D.measurableEmbedding_rootMap hT).integrableOn_map_iff,
    openCell, Set.preimage_image_eq _ (D.rootMap_injective hT), IntegrableOn, volume_pi,
    Measure.restrict_pi_pi]
  have h : ((fun m => Real.exp (-hookForm x z m)) ∘ rootMap T) =
      fun v : T → ℝ => ∏ e : T, Real.exp (-jackNode x z e * v e) := by
    funext v
    exact exp_hookForm_rootMap x z v
  rw [h]
  exact Integrable.fintype_prod (f := fun (e : T) y => Real.exp (-jackNode x z e * y))
    fun e => exp_neg_integrableOn_Ioi 0 (ht e)

/-- Let n > 0 and let G be a face of D with fewer than 2n − 1 boxes. Then the open cell of G
has normalized volume zero, since its preimage in the double star coordinates lies in a proper
subspace. -/
theorem Triangulation.hookVolume_openCell (D : Triangulation n) (hn : 0 < n)
    {G : Finset (Box n)} (hG : G ∈ D.faces) (hc : G.card ≠ 2 * n - 1) :
    hookVolume n (openCell G) = 0 := by
  obtain ⟨D₀, hD₀⟩ := exists_doubleStar_face hn
  let S := LinearMap.range (rootMap G)
  have hS : IsClosed (S : Set (Pair n ℝ)) := S.closed_of_finiteDimensional
  refine measure_mono_null (t := (S : Set (Pair n ℝ))) ?_ ?_
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
  rw [hookVolume, Measure.map_apply (measurable_linearMap _) hS.measurableSet,
    ← Submodule.comap_coe]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have hle : LinearMap.range (rootMap (doubleStar n)) ≤ S := by
    rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, htop]
  have h1 := Submodule.finrank_mono hle
  rw [finrank_range_rootMap (D₀.rootMap_injective hD₀), card_doubleStar hn,
    finrank_range_rootMap (D.rootMap_injective hG)] at h1
  have h2 := D.card_le hn hG
  omega

/-! ### The decomposition of ∇ₙ into open cells and the volume theorem -/

/-- The cone ∇ₙ as a subset of ℝⁿ × ℝⁿ. -/
def hookCone (n : ℕ) : Set (Pair n ℝ) := {m | InCone m}

/-- For v > 0 on G, the table extending v by zero is nonnegative and has support G. -/
theorem extendTable_pos {G : Finset (Box n)} {v : G → ℝ} (hv : ∀ e, 0 < v e) :
    (∀ e, 0 ≤ extendTable v e) ∧ support (extendTable v) = G := by
  constructor
  · intro e
    by_cases h : e ∈ G
    · simp only [extendTable, h, ↓reduceDIte]
      exact (hv _).le
    · simp [extendTable, h]
  · ext e
    by_cases h : e ∈ G <;> simp [extendTable, h, hv]

/-- ∇ₙ is the union of the open cells of the faces of a triangulation D. A point m of ∇ₙ is
∂t for a table t ≥ 0 whose support G is a face, and m lies in the open cell of G. -/
theorem Triangulation.hookCone_eq (D : Triangulation n) :
    hookCone n = ⋃ G ∈ D.faces, openCell G := by
  ext m
  simp only [hookCone, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hm
    obtain ⟨t, ⟨ht, hG, hb⟩, -⟩ := D.partition m hm
    refine ⟨support t, hG, fun e => t e, fun e _ => (mem_support t e).mp e.property, ?_⟩
    change boundary (extendTable _) = m
    convert hb using 2
    funext e
    by_cases h : e ∈ support t
    · simp [extendTable, h]
    · simp only [extendTable, h, ↓reduceDIte]
      exact (le_antisymm (not_lt.mp ((mem_support t e).not.mp h)) (ht e)).symm
  · rintro ⟨G, -, v, hv, rfl⟩
    exact boundary_inCone (extendTable_pos (fun e => hv e (Set.mem_univ _))).1

/-- The open cells of distinct faces of D are disjoint, by uniqueness of the table in the
definition of a triangulation. -/
theorem Triangulation.openCell_pairwiseDisjoint (D : Triangulation n) :
    (D.faces : Set (Finset (Box n))).Pairwise (Function.onFun Disjoint openCell) := by
  intro G hG G' hG' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro m ⟨v, hv, rfl⟩ ⟨v', hv', he⟩
  have hp := extendTable_pos (fun e => hv e (Set.mem_univ _))
  have hp' := extendTable_pos (fun e => hv' e (Set.mem_univ _))
  obtain ⟨u, -, uniq⟩ := D.partition (rootMap G v) (boundary_inCone hp.1)
  have h1 := uniq (extendTable v) ⟨hp.1, by rw [hp.2]; exact hG, rfl⟩
  have h2 := uniq (extendTable v') ⟨hp'.1, by rw [hp'.2]; exact hG', he⟩
  exact hne (hp.2.symm.trans ((congrArg support (h1.trans h2.symm)).trans hp'.2))

/-- The open cell of a face is measurable. -/
theorem Triangulation.measurableSet_openCell (D : Triangulation n) {G : Finset (Box n)}
    (hG : G ∈ D.faces) : MeasurableSet (openCell G) :=
  (D.measurableEmbedding_rootMap hG).measurableSet_image' <|
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- Mickler's `thm:volume` for a triangulation, in the variables tₑ. Let D be a triangulation
of ∇ₙ with n > 0, and let tᵢⱼ := zᵢ + xⱼ be positive. Then

  ∫_{∇ₙ} e^{−ξ(m)} dm = Σ_T ∏_{e ∈ T} 1/tₑ,

where the integral is for the normalized volume (`hookVolume`) and T runs over the faces of D
with 2n − 1 boxes. The open cells of the faces partition ∇ₙ. A face with 2n − 1 boxes
contributes ∏ 1/tₑ (`Triangulation.mickler2026_open_cell_integral`), and a smaller face has
volume zero (`Triangulation.hookVolume_openCell`). The left side does not involve D, so neither
does the right side. -/
theorem Triangulation.mickler2026_cone_integral (D : Triangulation n) (hn : 0 < n)
    (x z : Fin n → ℝ) (ht : ∀ e, 0 < jackNode x z e) :
    ∫ m in hookCone n, Real.exp (-hookForm x z m) ∂hookVolume n =
      ∑ T ∈ D.faces with T.card = 2 * n - 1, ∏ e ∈ T, (jackNode x z e)⁻¹ := by
  have hint (G : Finset (Box n)) (hG : G ∈ D.faces) :
      IntegrableOn (fun m => Real.exp (-hookForm x z m)) (openCell G) (hookVolume n) := by
    by_cases hc : G.card = 2 * n - 1
    · exact D.integrableOn_openCell hn hG hc x z ht
    · rw [IntegrableOn, Measure.restrict_eq_zero.mpr (D.hookVolume_openCell hn hG hc)]
      exact integrable_zero_measure
  rw [D.hookCone_eq, integral_biUnion_finset _ (fun G hG => D.measurableSet_openCell hG)
    D.openCell_pairwiseDisjoint hint, sum_filter]
  refine sum_congr rfl fun G hG => ?_
  split_ifs with hc
  · exact D.mickler2026_open_cell_integral hn hG hc x z ht
  · exact setIntegral_measure_zero _ (D.hookVolume_openCell hn hG hc)

/-- Mickler's `thm:volume` for a triangulation. Let D be a triangulation of ∇ₙ with n > 0, let
tᵢⱼ := zᵢ + xⱼ be positive, and let x^J_e := −β/tₑ be the Jack variables (`jackVariable`).
Then the volume master integral (`def:volmaster`) is

  φₙ := (−β)^{2n−1} ∫_{∇ₙ} e^{−ξ(m)} dm = Σ_T ∏_{e ∈ T} x^J_e,

the sum over the faces T of D with 2n − 1 boxes (`jackVolumeSum`). This is the manuscript's
expansion with every sign s_F equal to 1. The proof combines
`Triangulation.mickler2026_cone_integral` with ∏_{e ∈ T} (−β/tₑ) = (−β)^{2n−1} ∏_{e ∈ T} 1/tₑ.
The proof is ours. -/
theorem Triangulation.mickler2026_volume_expansion (D : Triangulation n) (hn : 0 < n) (β : ℝ)
    (x z : Fin n → ℝ) (ht : ∀ e, 0 < jackNode x z e) :
    (-β) ^ (2 * n - 1) * ∫ m in hookCone n, Real.exp (-hookForm x z m) ∂hookVolume n =
      jackVolumeSum D β (jackNode x z) := by
  rw [D.mickler2026_cone_integral hn x z ht, mul_sum, jackVolumeSum]
  refine sum_congr rfl fun T hT => ?_
  rw [(mem_filter.mp hT).2.symm]
  simp only [jackVariable, div_eq_mul_inv, prod_mul_distrib, prod_const]

end MacdonaldFlow.Hook
