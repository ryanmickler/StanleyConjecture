import StanleyConj.SchurFacts
import EnumerativeCombinatorics.SymmetricFunction.Schur.Pieri

/-!
# The horizontal correspondence in fixed-point coordinates

Written source: `notes/skew_flag_lr/flag_pushforward.md`, §§2–4
(29 December 2026).
Use the localized model of `UnionGrojnowski`, at plane weights (1,-1).
The fixed-point datum of the double cover has interleaved rows of the output
and input. We compute the invariant tangent Euler product, then compose the
resulting strip kernels. The identification with a geometric pushforward
is separate from this calculation.
-/

noncomputable section
namespace UnionCorr.Horizontal
open EnumerativeCombinatorics hiding lrCoeff
open Finset SymFun SchurFacts
open scoped Classical

/-- Hook product at the anti-diagonal, with the empty product equal to one. -/
def hooks (ρ : YoungDiagram) : ℚ :=
  ∏ c ∈ ρ.cells, ((ρ.arm c + ρ.leg c + 1 : ℕ) : ℚ)

/-- All hook lengths occurring in the fixed-point denominator are positive. -/
theorem hooks_ne (ρ : YoungDiagram) : hooks ρ ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => by positivity

/-- Euler class of the Hilbert tangent space, with the torus generator suppressed. -/
def euler (ρ : YoungDiagram) : ℚ := (-1)^ρ.size * hooks ρ ^ 2

/-- At leg length b upstairs, the involution keeps the first tangent weight
for b even and the second for b odd. The vertical weight upstairs is -1/2.
See the character calculation in §2 of the endpoint proof. -/
def invariant (a b : ℕ) : ℚ :=
  if b % 2 = 0 then a + 1 + (b : ℚ)/2 else -(a : ℚ) - ((b : ℚ)+1)/2

/-- The difference of the two heights is at most one in every column. -/
theorem column_gap {μ ν : YoungDiagram} (h : IsHorizontalStrip μ ν) (j : ℕ) :
    ν.colLen j = μ.colLen j ∨ ν.colLen j = μ.colLen j + 1 := by
  have ha : μ.colLen j ≤ ν.colLen j := by
    by_contra! ht
    have hm : (ν.colLen j,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr ht
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (h.1 hm))
  have hb : ν.colLen j ≤ μ.colLen j + 1 := by
    by_contra! ht
    have he := h.2 (μ.colLen j,j) (by
      simp only [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      omega) (μ.colLen j+1,j) (by
      simp only [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      omega) rfl
    simp at he
  omega

/-- Doubled column heights are sums of the two original heights. Output
rows are even upstairs, input rows odd, numbered from zero. -/
def stripEuler (μ ν : YoungDiagram) : ℚ :=
  (∏ c ∈ ν.cells, invariant (ν.arm c)
    (ν.colLen c.2 + μ.colLen c.2 - (2*c.1+1))) *
  ∏ c ∈ μ.cells, invariant (μ.arm c)
    (ν.colLen c.2 + μ.colLen c.2 - (2*c.1+2))

/-- Each old cell gives one pair of opposite signs. New cells contribute
a positive hook. This is the product identity in equation (3) of the endpoint
proof. The correspondence scheme and its tangent character are not formalized. -/
theorem stripEuler_eq {μ ν : YoungDiagram} (h : IsHorizontalStrip μ ν) :
    stripEuler μ ν = (-1)^μ.size * hooks μ * hooks ν := by
  let f (c : ℕ × ℕ) := invariant (ν.arm c)
    (ν.colLen c.2 + μ.colLen c.2 - (2*c.1+1))
  let g (c : ℕ × ℕ) := invariant (μ.arm c)
    (ν.colLen c.2 + μ.colLen c.2 - (2*c.1+2))
  let H (ρ : YoungDiagram) (c : ℕ × ℕ) := ((ρ.arm c + ρ.leg c + 1 : ℕ) : ℚ)
  have hp (c : ℕ × ℕ) (hc : c ∈ μ.cells) : f c * g c = -1 * H μ c * H ν c := by
    have hm : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
    rcases column_gap h c.2 with he | he
    · have h1 : ν.colLen c.2 + μ.colLen c.2 - (2*c.1+1) = 2*ν.leg c+1 := by
        unfold YoungDiagram.leg; omega
      have h2 : ν.colLen c.2 + μ.colLen c.2 - (2*c.1+2) = 2*μ.leg c := by
        unfold YoungDiagram.leg; omega
      simp [f,g,h1,h2,invariant,H, Nat.add_mod]
      ring
    · have h1 : ν.colLen c.2 + μ.colLen c.2 - (2*c.1+1) = 2*ν.leg c := by
        unfold YoungDiagram.leg; omega
      have h2 : ν.colLen c.2 + μ.colLen c.2 - (2*c.1+2) = 2*μ.leg c+1 := by
        unfold YoungDiagram.leg; omega
      simp [f,g,h1,h2,invariant,H, Nat.add_mod]
      ring
  have hn (c : ℕ × ℕ) (hc : c ∈ ν.cells \ μ.cells) : f c = H ν c := by
    have ha : c.1 < ν.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp (mem_sdiff.mp hc).1
    have hb : ¬ c.1 < μ.colLen c.2 := fun hh => (mem_sdiff.mp hc).2 (YoungDiagram.mem_iff_lt_colLen.mpr hh)
    have hg := column_gap h c.2
    have h1 : ν.colLen c.2 + μ.colLen c.2 - (2*c.1+1) = 0 := by omega
    have h2 : ν.leg c = 0 := by unfold YoungDiagram.leg; omega
    simp [f,H,invariant,h1,h2]
  have hs := YoungDiagram.cells_subset_iff.mpr h.1
  change (∏ c ∈ ν.cells, f c) * (∏ c ∈ μ.cells, g c) =
    (-1)^μ.cells.card * (∏ c ∈ μ.cells, H μ c) * ∏ c ∈ ν.cells, H ν c
  rw [← prod_sdiff hs, mul_assoc, ← prod_mul_distrib, prod_congr rfl hp,
    prod_congr rfl hn, prod_mul_distrib, prod_mul_distrib, prod_const,
    ← prod_sdiff hs (f := H ν)]
  ring

/-- Fixed points over μ for a single horizontal step of size r. -/
def nextShapes (μ : YoungDiagram) (r : ℕ) :=
  univ.filter fun ρ : (μ.size + r).Partition => IsHorizontalStrip μ (youngDiagramOf ρ)

/-- Horizontal chain count over ℚ. A negative step has no flags. -/
def chains : List ℤ → YoungDiagram → YoungDiagram → ℚ
  | [], μ, lam => if μ = lam then 1 else 0
  | i :: d, μ, lam => if i < 0 then 0 else
      ∑ ρ ∈ nextShapes μ i.toNat, chains d (youngDiagramOf ρ) lam

/-- Ambient restriction of a strip class at an incident fixed pair. -/
def stripClass (μ ν : YoungDiagram) : ℚ := euler μ * euler ν / stripEuler μ ν

/-- Equivariant convolution in the fixed-point model. The identity
correspondence has the diagonal Euler restriction. -/
def compose : List ℤ → YoungDiagram → YoungDiagram → ℚ
  | [], μ, lam => if μ = lam then euler μ else 0
  | i :: d, μ, lam => if i < 0 then 0 else
      ∑ ρ ∈ nextShapes μ i.toNat, stripClass μ (youngDiagramOf ρ) *
        compose d (youngDiagramOf ρ) lam / euler (youngDiagramOf ρ)

/-- Cancellation of the intermediate Euler factors, including zero steps. -/
theorem compose_eq (d : List ℤ) (μ lam : YoungDiagram) :
    compose d μ lam = (-1)^lam.size * hooks μ * hooks lam * chains d μ lam := by
  induction d generalizing μ with
  | nil =>
    rw [compose, chains]
    split_ifs with h
    · subst lam; unfold euler; ring
    · ring
  | cons i d ih =>
    rw [compose, chains]
    split_ifs
    · simp
    rw [mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    have h : IsHorizontalStrip μ (youngDiagramOf ρ) := (mem_filter.mp hρ).2
    rw [ih, stripClass, stripEuler_eq h]
    unfold euler
    have h1 := hooks_ne μ
    have h2 := hooks_ne (youngDiagramOf ρ)
    field_simp

/-- Pieri in the library power-sum coordinates. The input is the proved
one-row identity of EnumerativeCombinatorics (Pieri.lean, revision
21382f1a5df31de0b713e59fd2bd0f8318cd6bfa). -/
theorem oneStep (μ : YoungDiagram) (r : ℕ) :
    schur μ * hFun r = ∑ ρ ∈ nextShapes μ r, (schur (youngDiagramOf ρ) : SymFun ℚ) := by
  have hi : Function.Injective toSeries :=
    fun _ _ h => powerSumEquiv.injective (Subtype.ext h)
  apply hi
  rw [map_mul, toSeries_schur, toSeries_hFun, map_sum]
  simp only [toSeries_schur]
  rw [← schurFun_indiscrete, schurFun_mul_schurFun_indiscrete_rat]
  rfl

/-- The symmetric function of a horizontal word, zero if any part is negative. -/
def word (d : List ℤ) : SymFun ℚ := (d.map hInt).prod

/-- The horizontal chain count is the corresponding Schur coefficient.
Only one-row Pieri and orthonormality enter this induction. -/
theorem chains_eq (d : List ℤ) (μ lam : YoungDiagram) :
    chains d μ lam = hallForm (schur μ * word d) (schur lam) := by
  induction d generalizing μ with
  | nil => simp [chains, word, macdonald1995_i_eq_4_8_schur_orthonormal]
  | cons i d ih =>
    rw [chains, show word (i::d) = hInt i * word d by simp [word], hInt]
    split_ifs
    · simp [hallForm_zero_left]
    rw [← mul_assoc, oneStep, sum_mul]
    simp only [ih]
    simpa only [one_smul, one_mul] using
      (hallForm_sum_smul_left (nextShapes μ i.toNat) (fun _ => 1)
        (fun ρ => schur (youngDiagramOf ρ) * word d) (schur lam)).symm

/-- Row expansion of Jacobi–Trudi, equivalent to the column version
in §1 by inverting permutations and commuting complete functions. -/
def steps (ν : YoungDiagram) (σ : Equiv.Perm (Fin ν.length)) : List ℤ :=
  List.ofFn fun i => (ν.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)

/-- The determinant of the horizontal chain counts is the classical
Schur coefficient in the repository's input-first convention. -/
theorem signed_chains (μ ν lam : YoungDiagram) :
    (∑ σ : Equiv.Perm (Fin ν.length),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * chains (steps ν σ) μ lam) = lrCoeff μ ν lam := by
  rw [lrCoeff_eq_hallForm, schur_eq_sum ν le_rfl, mul_sum]
  simp only [mul_smul_comm, hallForm_sum_smul_left, chains_eq, word, steps,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply]

/-- Every signed word has the required total size, even with negative steps. -/
theorem steps_sum (ν : YoungDiagram) (σ : Equiv.Perm (Fin ν.length)) :
    (steps ν σ).sum = ν.size := by
  have h : ∑ i : Fin ν.length, ν.rowLen i = ν.size := by
    rw [YoungDiagram.size_eq_sum_rowLen, ← Fin.sum_univ_eq_sum_range]
  rw [steps, List.sum_ofFn, sum_add_distrib, sum_sub_distrib,
    Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ)), sub_add_cancel, ← Nat.cast_sum, h]

/-- The endpoint comparison in the localized model, equation (4) of §3.
R is the restriction in the product tangent space, before dividing
by the second Euler class. This formulation does not assume the LR rule. -/
def Endpoint (R : YoungDiagram → YoungDiagram → YoungDiagram → ℚ) : Prop :=
  ∀ (μ lam : YoungDiagram) (k : ℕ), lam.size = μ.size + k →
    ∀ d : List ℤ, d.sum = k →
    compose d μ lam = ∑ ρ : k.Partition,
      R μ (youngDiagramOf ρ) lam * compose d ⊥ (youngDiagramOf ρ) / euler (youngDiagramOf ρ)

/-- The normalization of the cone class in §1 of the endpoint proof. -/
def normalize (R : YoungDiagram → YoungDiagram → YoungDiagram → ℚ)
    (μ ν lam : YoungDiagram) : ℚ :=
  (-1)^lam.size * R μ ν lam / (hooks μ * hooks ν * hooks lam)

/-- The Euler factors in the endpoint comparison cancel term by term. -/
theorem endpoint_iff (R : YoungDiagram → YoungDiagram → YoungDiagram → ℚ) :
    Endpoint R ↔ ∀ (μ lam : YoungDiagram) (k : ℕ), lam.size = μ.size + k →
      ∀ d : List ℤ, d.sum = k →
      chains d μ lam = ∑ ρ : k.Partition,
        normalize R μ (youngDiagramOf ρ) lam * chains d ⊥ (youngDiagramOf ρ) := by
  unfold Endpoint
  refine forall_congr' fun μ => forall_congr' fun lam => forall_congr' fun k =>
    forall_congr' fun _ => forall_congr' fun d => forall_congr' fun _ => ?_
  have ha := hooks_ne μ
  have hb := hooks_ne lam
  have hc : hooks ⊥ = 1 := by simp [hooks]
  have hu : (-1 : ℚ)^lam.size * hooks μ * hooks lam ≠ 0 := by positivity
  rw [compose_eq]
  conv_rhs => rw [← mul_right_inj' hu, mul_sum]
  refine iff_of_eq (congrArg (fun x : ℚ => (-1 : ℚ)^lam.size * hooks μ * hooks lam * chains d μ lam = x) ?_)
  refine sum_congr rfl fun ρ _ => ?_
  rw [compose_eq, hc, euler, normalize]
  have hr := hooks_ne (youngDiagramOf ρ)
  field_simp
  ring_nf
  simp

/-- Summing against the Schur delta selects the prescribed diagram. -/
theorem select (k : ℕ) (ν : YoungDiagram) (h : ν.size = k) (f : YoungDiagram → ℚ) :
    (∑ ρ : k.Partition, f (youngDiagramOf ρ) * (if ν = youngDiagramOf ρ then 1 else 0)) =
      f ν := by
  obtain ⟨r,hr⟩ := exists_youngDiagramOf_eq ν h
  rw [sum_eq_single r]
  · simp [hr]
  · intro s _ hs
    simp [show ν ≠ youngDiagramOf s by
      rw [← hr]; exact fun he => hs (youngDiagramOf_injective k he.symm)]
  · simp

/-- Determinant extraction from the localized endpoint comparison for a
general restriction. No union, Jack or Macdonald theorem enters this proof. -/
theorem normalized_eq_lrCoeff_of_endpoint
    {R : YoungDiagram → YoungDiagram → YoungDiagram → ℚ} (h : Endpoint R)
    (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size) :
    normalize R μ ν lam = lrCoeff μ ν lam := by
  rw [← signed_chains]
  simp_rw [(endpoint_iff R).mp h μ lam ν.size hs _ (steps_sum ν _), mul_sum]
  rw [sum_comm]
  refine (select ν.size ν rfl (fun ρ => normalize R μ ρ lam)).symm.trans ?_
  refine sum_congr rfl fun ρ _ => ?_
  rw [← lrCoeff_bot_left, ← signed_chains, mul_sum]
  exact sum_congr rfl fun σ _ => mul_left_comm _ _ _

/-- Expand a homogeneous strip word against a test Schur function.
The degree condition is only on the total. Negative steps give zero. -/
theorem test_word (μ lam : YoungDiagram) (k : ℕ) (d : List ℤ) (α : YoungDiagram)
    (h : (α.size : ℤ) + d.sum = k) :
    hallForm (schur μ * (schur α * word d)) (schur lam) =
      ∑ ρ : k.Partition, hallForm (schur μ * schur (youngDiagramOf ρ)) (schur lam) *
        chains d α (youngDiagramOf ρ) := by
  induction d generalizing α with
  | nil =>
    simp only [List.sum_nil, add_zero, Nat.cast_inj] at h
    simpa only [word, List.map_nil, List.prod_nil, mul_one, chains] using
      (select k α h (fun ρ => hallForm (schur μ * schur ρ) (schur lam))).symm
  | cons i d ih =>
    rw [show word (i::d) = hInt i * word d by simp [word], hInt]
    split_ifs with hi
    · simp [chains, hi, hallForm_zero_left]
    rw [← mul_assoc (schur α), oneStep, sum_mul, mul_sum]
    have hh (s : Finset (α.size+i.toNat).Partition) :
        hallForm (∑ ρ ∈ s, schur μ * (schur (youngDiagramOf ρ) * word d)) (schur lam) =
          ∑ ρ ∈ s, hallForm (schur μ * (schur (youngDiagramOf ρ) * word d)) (schur lam) := by
      simpa only [one_smul, one_mul] using hallForm_sum_smul_left s (fun _ => 1)
        (fun ρ => schur μ * (schur (youngDiagramOf ρ) * word d)) (schur lam)
    rw [hh]
    simp only [chains, hi, ↓reduceIte, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ih _ ?_
    rw [YoungDiagram.size, card_cells_youngDiagramOf]
    rw [List.sum_cons] at h
    omega

/-- An independent way to verify the endpoint comparison from a formula for
the fixed-point restriction in power-sum coordinates. This implication is
separate from determinant extraction. -/
theorem endpoint_of_hall {R : YoungDiagram → YoungDiagram → YoungDiagram → ℚ}
    (h : ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      normalize R μ ν lam = hallForm (schur μ * schur ν) (schur lam)) : Endpoint R := by
  rw [endpoint_iff]
  intro μ lam k hs d hd
  have ht : ((⊥ : YoungDiagram).size : ℤ) + d.sum = k := by
    simp [hd, YoungDiagram.size]
  have he := test_word μ lam k d ⊥ ht
  rw [schur_bot, one_mul] at he
  rw [chains_eq, he]
  refine sum_congr rfl fun ρ _ => ?_
  have hy : (youngDiagramOf ρ).size = k := card_cells_youngDiagramOf ρ
  rw [h μ (youngDiagramOf ρ) lam (by rw [hy, hs])]

/-- The column word in equation (2), with arbitrary zero padding. -/
def columnSteps (ν : YoungDiagram) {l : ℕ} (σ : Equiv.Perm (Fin l)) : List ℤ :=
  List.ofFn fun j => (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j

/-- The signed chain formula with the indexing of §1, for every
determinant size at least the length of the second diagram. -/
theorem column_sum (μ ν lam : YoungDiagram) {l : ℕ} (hl : ν.length ≤ l) :
    (∑ σ : Equiv.Perm (Fin l),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * chains (columnSteps ν σ) μ lam) = lrCoeff μ ν lam := by
  have he : (schur ν : SymFun ℚ) = ∑ σ : Equiv.Perm (Fin l),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • word (columnSteps ν σ) := by
    rw [← det_jtMat ν hl, Matrix.det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [word, columnSteps, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    rfl
  rw [lrCoeff_eq_hallForm, he, mul_sum]
  simp only [mul_smul_comm, hallForm_sum_smul_left, chains_eq]

end UnionCorr.Horizontal
