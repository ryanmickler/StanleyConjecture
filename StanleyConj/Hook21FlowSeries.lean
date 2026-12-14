import StanleyConj.Hook21FlowMeszaros
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The convergent master sum over ∇ₙ

Notation is as in `Hook21FlowMeszaros`, with K = ℝ. Write ∇ₙ^ℤ for the set of integral points
of ∇ₙ, with no bound on their size (`ConePoint`), and let D be a triangulation of ∇ₙ in Lean's
sense. The Mészáros variables are xₑ := η Mₑ/(1 − Mₑ), with Mᵢⱼ = Zᵢ Xⱼ. The name follows
Mickler's draft *One decomposition and two kernels* (`hidden_structure_2/two_kernels.tex`,
August 2026), which calls the variables xₑ Mészáros variables; the September manuscript calls
them the variables xₑ (`def:kernel`).

Assume 0 ≤ Mₑ < 1 for every box e. Then for every real η the master sum
    Φₙ := Σ_{m ∈ ∇ₙ^ℤ} η^{v(m)} k(x,m)
of `def:master` converges unconditionally to the rational form 𝓑_F / Δ with F(h) = η^h
(`Triangulation.mickler2026_master_sum`). For η ≠ 0 its value is the face polynomial Φₙ^D at the
Mészáros variables (`Triangulation.mickler2026_triangulation_hasSum`). The manuscript assumes
0 < Mₑ < 1, that is tₑ > 0.

The value on each open face is the lattice evaluation `lem:trievallat`. The integral points
whose face is G are the sums Σ_{e ∈ G} (aₑ + 1) pₑ with aₑ ∈ ℕ, so their kernels sum to
∏_{e ∈ G} Mₑ/(1 − Mₑ) (`Triangulation.mickler2026_open_face_kernel`).

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`): `def:master`,
`lem:trievallat` (cf. `lem:evallat`) and `thm:triexpansion`. The identification of the series
with the rational form 𝓑_F / Δ is ours.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- If the real families f and g have sums x and y, then (a,b) ↦ f(a) g(b) has sum x · y.
Unconditional summation of real families is absolute, which permits the product. -/
private theorem hasSum_tensor {α β : Type} {f : α → ℝ} {g : β → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : α × β => f p.1 * g p.2) (x*y) := by
  exact hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    hf.summable.norm hg.summable.norm)

/-- For a finite set ι and reals rᵢ with 0 ≤ rᵢ < 1, the family a ↦ ∏ᵢ rᵢ^{aᵢ + 1}, indexed
by a : ι → ℕ, has sum ∏ᵢ rᵢ/(1 − rᵢ). -/
theorem positive_geometric (ι : Type) [Fintype ι] (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i < 1) :
    HasSum (fun a : ι → ℕ => ∏ i, r i ^ (a i + 1)) (∏ i, r i / (1-r i)) := by
  classical
  revert r
  refine Fintype.induction_empty_option (P := fun α [Fintype α] =>
    ∀ r : α → ℝ, (∀ i, 0 ≤ r i) → (∀ i, r i < 1) →
    HasSum (fun a : α → ℕ => ∏ i, r i ^ (a i + 1)) (∏ i, r i / (1-r i))) ?_ ?_ ?_ ι
  · intro α β _ e ih r hr hu
    let _ := Fintype.ofEquiv β e.symm
    have h := ih (r ∘ e) (fun i => hr _) (fun i => hu _)
    rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).hasSum_iff, ← e.prod_comp (fun i => r i / (1-r i))]
    refine h.congr_fun fun a => ?_
    rw [Function.comp_apply, ← e.prod_comp]
    simp
  · intro r _ _
    simp
  · intro α _ ih r hr hu
    have ha : HasSum (fun i : ℕ => r none ^ (i+1)) (r none / (1-r none)) := by
      simpa only [div_eq_mul_inv, pow_succ'] using
        (hasSum_geometric_of_lt_one (hr none) (hu none)).mul_left (r none)
    have hb := ih (fun i => r (some i)) (fun i => hr _) (fun i => hu _)
    have hc := hasSum_tensor ha hb
    rw [Fintype.prod_option, ← (Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ)).symm.hasSum_iff]
    refine hc.congr_fun fun a => ?_
    simp [Fintype.prod_option]

/-- The set ∇ₙ^ℤ of integral points m of ∇ₙ, with no bound on their size. -/
abbrev ConePoint (n : ℕ) := {m : Margins n // InCone m}

/-- For a : G → ℕ, the table with entry aₑ + 1 at each box e of G and 0 elsewhere. For G = ∅
it is the zero table. -/
def openTable (G : Finset (Box n)) (a : G → ℕ) (e : Box n) : ℤ :=
  if h : e ∈ G then (a ⟨e,h⟩ : ℤ) + 1 else 0

/-- The table with entries aₑ + 1 on G and 0 elsewhere is nonnegative. -/
theorem openTable_nonneg (G : Finset (Box n)) (a : G → ℕ) (e : Box n) :
    0 ≤ openTable G a e := by unfold openTable; split <;> omega

/-- The table with entries aₑ + 1 on G and 0 elsewhere has support G. -/
@[simp] theorem support_openTable (G : Finset (Box n)) (a : G → ℕ) :
    support (openTable G a) = G := by
  ext e
  by_cases h : e ∈ G <;> simp [openTable,h]

/-- The integral point Σ_{e ∈ G} (aₑ + 1) pₑ of ∇ₙ, the margins of the table with entries
aₑ + 1 on G. -/
def openPoint (G : Finset (Box n)) (a : G → ℕ) : ConePoint n :=
  ⟨boundary (openTable G a),boundary_inCone (openTable_nonneg G a)⟩

namespace Triangulation
variable (D : Triangulation n)

/-- The face of D containing the integral point m in its relative interior: the support of
the unique integral table of m on a face of D. -/
def face (m : ConePoint n) :=
  support (D.mickler2026_open_face_lattice_partition m.property).choose

/-- The face of an integral point is a face of D. -/
theorem face_mem (m : ConePoint n) : D.face m ∈ D.faces :=
  (D.mickler2026_open_face_lattice_partition m.property).choose_spec.1.1.2

/-- If G is a face of D, the point Σ_{e ∈ G} (aₑ + 1) pₑ has face G. -/
theorem face_openPoint {G : Finset (Box n)} (hg : G ∈ D.faces) (a : G → ℕ) :
    D.face (openPoint G a) = G := by
  let h := D.mickler2026_open_face_lattice_partition (openPoint G a).property
  exact (congrArg support (D.unique h.choose_spec.1.1
    (show D.OnFace (openTable G a) from ⟨openTable_nonneg G a, by rwa [support_openTable]⟩)
    h.choose_spec.1.2)).trans (support_openTable _ _)

include D in
/-- If G is a face of D, the map a ↦ Σ_{e ∈ G} (aₑ + 1) pₑ from functions G → ℕ to ∇ₙ^ℤ is
injective. -/
theorem openPoint_injective {G : Finset (Box n)} (hg : G ∈ D.faces) :
    Function.Injective (openPoint G) := by
  intro a b he
  have hf (c : G → ℕ) : D.OnFace (openTable G c) :=
    ⟨openTable_nonneg G c,by rwa [support_openTable]⟩
  have hh := D.unique (hf a) (hf b) (congrArg Subtype.val he)
  funext e
  simpa [openTable,e.property] using congrFun hh e.val

/-- Every m ∈ ∇ₙ^ℤ equals Σ_{e ∈ G} (aₑ + 1) pₑ for its face G and some a : G → ℕ. -/
theorem mem_range_openPoint (m : ConePoint n) : m ∈ Set.range (openPoint (D.face m)) := by
  let h := D.mickler2026_open_face_lattice_partition m.property
  let t := h.choose
  let a : D.face m → ℕ := fun e => (t e.val - 1).toNat
  refine ⟨a,Subtype.ext ?_⟩
  change boundary (openTable _ _) = m.val
  refine Eq.trans (congrArg boundary (show openTable _ a = t from ?_)) h.choose_spec.1.2
  funext e
  have hl : 0 ≤ t e := h.choose_spec.1.1.1 e
  have hi : e ∈ D.face m ↔ 0 < t e := mem_support _ _
  unfold openTable
  by_cases hx : e ∈ D.face m
  · rw [dite_eq_left hx]
    have := hi.mp hx
    change ((t e - 1).toNat : ℤ) + 1 = t e
    omega
  · rw [dite_eq_right hx]
    have := mt hi.mpr hx
    omega

/-- Assume 0 ≤ Mₑ < 1 for every box e, and let G be a face of D. Then the kernels k(x,m) of
the points m ∈ ∇ₙ^ℤ whose face is G have sum ∏_{e ∈ G} Mₑ/(1 − Mₑ). This is the middle
expression of `lem:trievallat`, the evaluation on a unimodular open face; its final form
η^{−|G|} ∏_{e ∈ G} xₑ follows by `meszaros_prod`. -/
theorem mickler2026_open_face_kernel {X Z : Fin n → ℝ}
    (hl : ∀ e, 0 ≤ node X Z e) (hu : ∀ e, node X Z e < 1)
    {G : Finset (Box n)} (hg : G ∈ D.faces) :
    HasSum (fun m : ConePoint n => if D.face m = G then kernel X Z m.val else 0)
      (rayProduct (node X Z) G) := by
  rw [← (D.openPoint_injective hg).hasSum_iff]
  · rw [rayProduct, ← prod_finset_coe]
    refine (positive_geometric G (fun i => node X Z i) (fun i => hl _) (fun i => hu _)).congr_fun ?_
    intro a
    simp only [Function.comp_apply, D.face_openPoint hg, ite_true]
    simp only [openPoint]
    rw [mickler2026_kernel_table _ _ (openTable_nonneg G a)]
    rw [← prod_subset (subset_univ G) (fun e _ he => by simp [openTable,he]),
      ← prod_finset_coe]
    apply prod_congr rfl
    intro i _
    simp [openTable]
  · intro m hm
    have hne : D.face m ≠ G := by
      intro he
      subst G
      exact hm (D.mem_range_openPoint m)
    simp [hne]

/-- Assume 0 ≤ Mₑ < 1 for every box e. For every weight F : ℕ → ℝ, the family
m ↦ F(v(m)) k(x,m) over ∇ₙ^ℤ has sum Σ_{G ∈ D} F(#V(G)) ∏_{e ∈ G} Mₑ/(1 − Mₑ). The empty
face gives the term F(0) of the origin. -/
theorem hasSum_faces (F : ℕ → ℝ) {X Z : Fin n → ℝ}
    (hl : ∀ e, 0 ≤ node X Z e) (hu : ∀ e, node X Z e < 1) :
    HasSum (fun m : ConePoint n => F (occupied m.val) * kernel X Z m.val)
      (∑ G ∈ D.faces, F (vertices G) * rayProduct (node X Z) G) := by
  have h (G : Finset (Box n)) (hg : G ∈ D.faces) :=
    (D.mickler2026_open_face_kernel hl hu hg).mul_left (F (vertices G))
  refine (hasSum_sum h).congr_fun fun m => ?_
  have he : occupied m.val = vertices (D.face m) := by
    let ht := D.mickler2026_open_face_lattice_partition m.property
    exact (congrArg occupied ht.choose_spec.1.2.symm).trans
      (mickler2026_positive_coordinates ht.choose_spec.1.1.1)
  rw [sum_eq_single_of_mem (D.face m) (D.face_mem m)]
  · simp [he]
  · intro G _ hne
    simp [Ne.symm hne]

include D in
/-- Assume 0 ≤ Mₑ < 1 for every box e. For every real η, the series
Σ_{m ∈ ∇ₙ^ℤ} η^{v(m)} k(x,m) of `def:master` converges unconditionally to the rational form
Φₙ = 𝓑_F / Δ with F(h) = η^h. The statement does not depend on D; the proof uses a
triangulation, for example `staircase n`. This comparison with the bounded polytope is
ours. -/
theorem mickler2026_master_sum (η : ℝ) {X Z : Fin n → ℝ}
    (hl : ∀ e, 0 ≤ node X Z e) (hu : ∀ e, node X Z e < 1) :
    HasSum (fun m : ConePoint n => η ^ occupied m.val * kernel X Z m.val) (master η X Z) := by
  have hm (e) := (sub_pos.mpr (hu e)).ne'
  have hz : delta (node X Z) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  rw [master, D.bounded_eq_delta_sum _ hm,mul_div_cancel_left₀ _ hz]
  exact D.hasSum_faces _ hl hu

/-- Assume η ≠ 0 and 0 ≤ Mₑ < 1 for every box e. Then the series Σ_{m ∈ ∇ₙ^ℤ} η^{v(m)} k(x,m)
of `def:master` has sum Φₙ^D(x; η) at the Mészáros variables xₑ = η Mₑ/(1 − Mₑ). This is
`thm:triexpansion` in the manuscript's convergent form, with the exponent c(G) written as
#V(G) − |G|. -/
theorem mickler2026_triangulation_hasSum {η : ℝ} (hη : η ≠ 0) {X Z : Fin n → ℝ}
    (hl : ∀ e, 0 ≤ node X Z e) (hu : ∀ e, node X Z e < 1) :
    HasSum (fun m : ConePoint n => η ^ occupied m.val * kernel X Z m.val)
      (forestSum D η (meszaros η (node X Z))) := by
  rw [← D.mickler2026_triangulation_expansion hη (fun e => (sub_pos.mpr (hu e)).ne')]
  exact D.mickler2026_master_sum _ hl hu

end Triangulation
end MacdonaldFlow.Hook
