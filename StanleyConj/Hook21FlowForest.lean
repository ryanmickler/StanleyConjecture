import StanleyConj.Hook21FlowWall
import StanleyConj.Hook21FlowGeometry
import StanleyConj.Hook21FlowSeries

/-!
# Connected components in the triangulation polynomial

Notation is as in `Hook21FlowMeszaros` and `Hook21FlowTriangulation`. For a set G of boxes,
V(G) is the set of rows and columns met by G, with #V(G) elements, and c(G) is the number of
connected components of the bipartite graph with vertex set V(G) and edge set G. Let D be a
triangulation of ∇ₙ in Lean's sense. The Mészáros variables are xₑ := η Mₑ/(1 − Mₑ), with
Mᵢⱼ = Zᵢ Xⱼ. The name follows Mickler's draft *One decomposition and two kernels*
(`hidden_structure_2/two_kernels.tex`, August 2026), which calls the variables xₑ Mészáros
variables; the September manuscript calls them the variables xₑ (`def:kernel`).

For a face G of D this module proves that the roots pₑ, e ∈ G, are linearly independent
(`Triangulation.mickler2026_face_independent`) and that #V(G) = |G| + c(G)
(`Triangulation.mickler2026_face_components`). The proof is linear algebra. The difference
map, which sends a function on V(G) to its differences across the boxes of G, is surjective,
since a left inverse of the root matrix of G supplies a preimage. Its null space consists of
the functions constant on each component. Hence the exponent #V(G) − |G| of
`Hook21FlowMeszaros` equals c(G), the exponent in `thm:triexpansion`.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`): `def:triangulation`,
`lem:forestface` (i) and `thm:triexpansion`. In the manuscript the roots of each cone of a
triangulation are independent by `def:triangulation`, and `lem:forestface` (i) shows that the
roots of G are independent exactly when G is a forest, in which case #V(G) = |G| + c(G). For
the root polytope Q_G this is stated in §3 of Kálmán and Postnikov, *Root polytopes, Tutte
polynomials, and a duality theorem for bipartite graphs*, Proc. Lond. Math. Soc. 114 (2017),
numbered as in arXiv:1602.04449v1, who cite Postnikov 2009, Lemma 12.5: a set of vertices of
Q_G is affinely independent exactly when its edges form a forest. Lean
does not formalize forests. It derives independence from the uniqueness of coordinates in
Lean's triangulations and the count from independence. These proofs are ours.
-/

noncomputable section
open Finset Module

namespace MacdonaldFlow.Hook
variable {n : ℕ} {G : Finset (Box n)}

/-- For a real vector x on G, the table on E with the values of x on G and 0 elsewhere. -/
def extendTable (x : G → ℝ) (e : Box n) := if h : e ∈ G then x ⟨e,h⟩ else 0

/-- The root matrix of G: the linear map x ↦ Σ_{e ∈ G} xₑ pₑ from ℝ^G to ℝⁿ × ℝⁿ, whose
columns are the roots pₑ, e ∈ G. -/
def rootMap (G : Finset (Box n)) : (G → ℝ) →ₗ[ℝ] Pair n ℝ where
  toFun x := boundary (extendTable x)
  map_add' x y := by
    rw [← boundary_add]
    congr 1
    funext e
    by_cases h : e ∈ G <;> simp [extendTable,h]
  map_smul' a x := by
    rw [RingHom.id_apply,← boundary_smul]
    congr 1
    funext e
    by_cases h : e ∈ G <;> simp [extendTable,h]

/-- The root matrix of G sends the unit vector of a box (i,j) of G to pᵢⱼ = (eᵢ, eⱼ). -/
theorem rootMap_single (e : G) :
    rootMap G (Pi.single e 1) = (Pi.single e.val.1 1,Pi.single e.val.2 1) := by
  have ht (p : Box n) : extendTable (Pi.single e (1 : ℝ)) p = if p = e.val then 1 else 0 := by
    by_cases h : p ∈ G
    · simp [extendTable,h,Pi.single_apply,Subtype.ext_iff]
    · have he : p ≠ e.val := fun hh => h (hh ▸ e.property)
      simp [extendTable,h,he]
  change boundary (extendTable _) = _
  apply Prod.ext
  · funext i
    simp [boundary,ht,Prod.ext_iff,Pi.single_apply,ite_and]
  · funext j
    simp [boundary,ht,Prod.ext_iff,Pi.single_apply,ite_and,and_comm]

/-- If G is a face of D, the root matrix of G is injective. The positive and negative parts of
a relation x give two nonnegative tables supported on G with equal margins. Uniqueness of
coordinates in D makes them equal, so x = 0. -/
theorem Triangulation.rootMap_injective (D : Triangulation n) (hg : G ∈ D.faces) :
    Function.Injective (rootMap G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let y : G → ℝ := fun e => max (-x e) 0
  have hy (e) : 0 ≤ y e := le_max_right _ _
  have hx' (e) : 0 ≤ (x+y) e := by
    change 0 ≤ x e + max (-x e) 0
    linarith [le_max_left (-x e) 0]
  have ht (v : G → ℝ) (hv : ∀ e, 0 ≤ v e) :
      (∀ p, 0 ≤ extendTable v p) ∧ support (extendTable v) ∈ D.faces := by
    refine ⟨fun p => by unfold extendTable; split; exact hv _; exact le_rfl, D.subface ?_ hg⟩
    intro p hp
    by_contra h
    simp [extendTable,h] at hp
  have h := D.partition _ (boundary_inCone (ht y hy).1)
  have he : rootMap G (x+y) = rootMap G y := by rw [map_add,hx,zero_add]
  have hh := h.unique ⟨(ht (x+y) hx').1,(ht (x+y) hx').2,he⟩
    ⟨(ht y hy).1,(ht y hy).2,rfl⟩
  funext e
  simpa [extendTable,e.property] using congrFun hh e.val

/-- The set V(G) of rows and columns met by G, as the disjoint union of the rows and the
columns that occur in G. Rows and columns not met by G are excluded. -/
abbrev Incident (G : Finset (Box n)) :=
  (G.image Prod.fst : Type) ⊕ (G.image Prod.snd : Type)

/-- The row i of a box (i,j) of G, as an element of V(G). -/
def rowEnd (e : G) : Incident G := .inl ⟨e.val.1,mem_image_of_mem _ e.property⟩

/-- The column j of a box (i,j) of G, as an element of V(G). -/
def colEnd (e : G) : Incident G := .inr ⟨e.val.2,mem_image_of_mem _ e.property⟩

/-- The connected components of G: the classes of V(G) under the equivalence relation
generated by joining the row and the column of each box of G. -/
def Components (G : Finset (Box n)) :=
  Quot (fun a b : Incident G => ∃ e : G, a = rowEnd e ∧ b = colEnd e)

instance : Finite (Components G) := Quot.finite _

/-- The difference map: the linear map sending a function f on V(G) to the function
(i,j) ↦ f(i) − f(j) on the boxes (i,j) of G. -/
def differences (G : Finset (Box n)) : (Incident G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun f e := f (rowEnd e) - f (colEnd e)
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp [mul_sub]

/-- If G is a face of D, the difference map of G is surjective. Given w on G, let L be a left
inverse of the root matrix and λ(p) := Σ_{e ∈ G} wₑ L(p)ₑ. The function with value λ(eᵢ, 0) at
row i and −λ(0, eⱼ) at column j has differences λ(pᵢⱼ) = w(i,j). -/
theorem Triangulation.differences_surjective (D : Triangulation n) (hg : G ∈ D.faces) :
    Function.Surjective (differences G) := by
  obtain ⟨L,hL⟩ := (rootMap G).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (D.rootMap_injective hg))
  intro w
  let f : Pair n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∑ e, w e * L p e
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_left_comm] }
  refine ⟨Sum.elim (fun i => f (Pi.single i.val 1,0)) (fun j => -f (0,Pi.single j.val 1)),?_⟩
  funext e
  change f (Pi.single e.val.1 1,0) - -f (0,Pi.single e.val.2 1) = w e
  rw [sub_neg_eq_add,← map_add,Prod.mk_add_mk,add_zero,zero_add,← rootMap_single e]
  have he : L (rootMap G (Pi.single e 1)) = Pi.single e 1 :=
    LinearMap.congr_fun hL _
  simp [f,he,Pi.single_apply]

/-- The functions on V(G) with zero differences across every box of G are the functions
constant on each component. This is a linear equivalence between the functions on the
components and the null space of the difference map. -/
def componentEquiv (G : Finset (Box n)) :
    (Components G → ℝ) ≃ₗ[ℝ] LinearMap.ker (differences G) where
  toFun f := ⟨fun a => f (Quot.mk _ a), by
    apply LinearMap.mem_ker.mpr
    funext e
    exact sub_eq_zero.mpr (congrArg f (Quot.sound ⟨e,rfl,rfl⟩))⟩
  invFun v := Quot.lift v.val (by
    rintro _ _ ⟨e,rfl,rfl⟩
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp v.property) e))
  left_inv f := by funext a; exact Quot.inductionOn a fun _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If G is a face of D, then #V(G) = |G| + c(G), also for G = ∅. Rank–nullity for the
surjective difference map gives #V(G) = |G| + c(G). This is the count of `lem:forestface` (i)
for faces of a triangulation in Lean's sense. -/
theorem Triangulation.mickler2026_face_components (D : Triangulation n) (hg : G ∈ D.faces) :
    vertices G = G.card + Nat.card (Components G) := by
  classical
  let _ := Fintype.ofFinite (Components G)
  have h := (differences G).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D.differences_surjective hg),finrank_top,
    ← (componentEquiv G).finrank_eq] at h
  simpa only [vertices_eq,Incident,Nat.card_eq_fintype_card,finrank_pi,
    Fintype.card_sum,Fintype.card_coe] using h.symm

/-- If G is a face of D, the exponent #V(G) − |G| equals c(G). -/
theorem Triangulation.exponent_eq_components (D : Triangulation n) (hg : G ∈ D.faces) :
    componentExponent G = (Nat.card (Components G) : ℤ) := by
  rw [componentExponent,D.mickler2026_face_components hg]
  omega

/-- Let K be a field, η ≠ 0 and Mₑ ≠ 1 for every box e. Then for every triangulation D in
Lean's sense
    Φₙ = Σ_{G ∈ D} η^{c(G)} ∏_{e ∈ G} xₑ,
where Φₙ = 𝓑_F / Δ with F(h) = η^h is the rational form of the master sum and xₑ are the
Mészáros variables. This is `thm:triexpansion` for the rational form, with the exponent c(G)
of the manuscript. -/
theorem Triangulation.mickler2026_master_eq_forest_sum (D : Triangulation n)
    {K : Type} [Field K] {η : K} (hη : η ≠ 0) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    master η X Z = ∑ G ∈ D.faces, η ^ Nat.card (Components G) *
      ∏ e ∈ G, meszaros η (node X Z) e := by
  rw [D.mickler2026_triangulation_expansion hη hm,forestSum]
  exact sum_congr rfl fun G hg => by rw [D.exponent_eq_components hg,zpow_natCast]

/-- If G is a face of D, the roots pᵢⱼ = (eᵢ, eⱼ), (i,j) ∈ G, are linearly independent over ℝ.
In the manuscript this independence is part of `def:triangulation`, and `lem:forestface` (i)
characterizes it by G being a forest. Lean derives it from the uniqueness of coordinates
(`Triangulation.rootMap_injective`). -/
theorem Triangulation.mickler2026_face_independent (D : Triangulation n) (hg : G ∈ D.faces) :
    LinearIndependent ℝ (fun e : G =>
      ((Pi.single e.val.1 1,Pi.single e.val.2 1) : Pair n ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx e
  simp_rw [← rootMap_single,← map_smul,← map_sum] at hx
  have he := D.rootMap_injective hg (hx.trans (map_zero _).symm)
  simpa [Finset.sum_apply,Pi.single_apply] using congrFun he e

/-- Assume η ≠ 0 and, over ℝ, 0 ≤ Mₑ < 1 for every box e. Then for every triangulation D in
Lean's sense the series Σ_{m ∈ ∇ₙ^ℤ} η^{v(m)} k(x,m) of `def:master` has sum
Σ_{G ∈ D} η^{c(G)} ∏_{e ∈ G} xₑ. This is `thm:triexpansion` in the manuscript's convergent
form, with the exponent c(G). -/
theorem Triangulation.mickler2026_lattice_sum_eq_forest_sum (D : Triangulation n)
    {η : ℝ} (hη : η ≠ 0) {X Z : Fin n → ℝ}
    (hl : ∀ e, 0 ≤ node X Z e) (hu : ∀ e, node X Z e < 1) :
    HasSum (fun m : ConePoint n => η ^ occupied m.val * kernel X Z m.val)
      (∑ G ∈ D.faces, η ^ Nat.card (Components G) * ∏ e ∈ G, meszaros η (node X Z) e) := by
  rw [← D.mickler2026_master_eq_forest_sum hη (fun e => (sub_pos.mpr (hu e)).ne')]
  exact D.mickler2026_master_sum η hl hu

end MacdonaldFlow.Hook
