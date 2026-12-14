import StanleyConj.MacdonaldFlowKernelInversion
import StanleyConj.MacdonaldFlowShiftPair

/-!
# The subset sum of one block and the elementary shift

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 1 shows that one block of intermediate
vertices acts on the source letters as one elementary shift. This
module completes the inversion formula (4) of the source note and
identifies its value with the coefficient of the elementary shift.

## Notation

Work in ℚ(q,t) (`QQt`) with z := t/q, u := t⁻¹, β := q/t = z⁻¹ and
η := 1 − z. Let x be an alphabet, S a finite set of available letters,
ρ_S(i) the residue of `MacdonaldFlowKernelSource`, P_k(S) the transform
of k positions of `positions` and I_{n,d} the inversion combination of
`invertBlock`. For I ⊆ S put

    Π_S(I) := ∏_{i ∈ I} ∏_{j ∈ S ∖ I} (xᵢ − z xⱼ)/(xᵢ − xⱼ)   (`crossProduct`).

For distinct nonzero letters this is the product ∏ Ω_z(xⱼ/xᵢ) in the
subset sum T_h of the source note, with Ω_z(v) := (1 − z v)/(1 − v).
For an alphabet X of n letters, a shift vector a and the letters
yⱼ := u^(aⱼ) Xⱼ, write Π(I) for Π_S(I) with S = {0, …, n−1} and the
letters y in place of x. The elementary shift coefficient
(`MacdonaldFlow.shiftCoeff`) of a subset I of {0, …, n−1} is

    σ_X(a, I) := β^C(|I|,2) ∏_{j ∈ I} ∏_{l ∉ I} (y_l − β yⱼ)/(y_l − yⱼ),

with C(m,2) := m(m − 1)/2. It is the coefficient of the shift of the
letters in I in the Macdonald difference operator of degree |I|. Put
E(n,d) := n d − C(d+1,2).

## Main results

* `MacdonaldFlow.Kernel.subset_inversion`: for pairwise distinct
  nonzero letters and d ≤ |S|,
  I_{|S|,d}(k ↦ P_k(S)) = ∑_{I ⊆ S, |I| = d} Π_S(I) f(S ∖ I).
  This is the inversion formula (4).
* `MacdonaldFlow.Kernel.crossProduct_shift`:
  z^(−E(n,|I|)) Π(I) = σ_X(a, I) on the letters u^(aⱼ) Xⱼ.
* `MacdonaldFlow.Kernel.elementary_shift`: the inverted transform of one
  block, scaled by z^(−E(n,d)), is the elementary shift of degree d.

## Sources

The inversion formula (4), the subset sum T_h and the scalar
z^(−E(n,d)) relating it to the difference operator are in the note
`bdd_kernel_flows.md`, §2, and its subsection “Composing the blocks”,
on the unpushed branch `codex/bdd-circular-lattice` (commit `fd31fdf`).
The proof of `subset_inversion` removes one selected letter at a time
and does not use a shuffle formula. The Lean outline is step 1 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {ι : Type*} [DecidableEq ι] {x : ι → QQt} {S I : Finset ι}

/-- The product Π_S(I) := ∏_{i ∈ I} ∏_{j ∈ S ∖ I} (xᵢ − z xⱼ)/(xᵢ − xⱼ) over
selected letters i ∈ I and unselected letters j ∈ S ∖ I. For distinct
nonzero letters it is the product ∏ Ω_z(xⱼ/xᵢ) in the subset sum T_h of
the source note. On the full alphabet it is a power of z times the
elementary shift coefficient (`crossProduct_shift`). -/
def crossProduct (x : ι → QQt) (S I : Finset ι) : QQt :=
  ∏ i ∈ I, ∏ j ∈ S \ I, (x i - z * x j) / (x i - x j)

/-- For I ⊆ S and i ∈ I, ρ_S(i) Π_{S∖{i}}(I ∖ {i}) = ρ_I(i) Π_S(I). The
factors of xᵢ against the other selected letters form the residue of i
in I. -/
theorem cross_erase (x : ι → QQt) (hs : I ⊆ S) {i : ι} (hi : i ∈ I) :
    residue z x S i * crossProduct x (S.erase i) (I.erase i) =
      residue z x I i * crossProduct x S I := by
  have hd : S.erase i \ I.erase i = S \ I := by
    ext j
    by_cases h : j = i <;> simp [h, hi]
  have he : I.erase i ∪ (S \ I) = S.erase i := by
    ext j
    simp only [mem_erase, mem_union, mem_sdiff]
    by_cases h : j ∈ I
    · simp [h, hs h]
    · have : j ≠ i := fun e => h (e ▸ hi)
      simp [h, this]
  have hj : Disjoint (I.erase i) (S \ I) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_erase.mp h).2
  unfold crossProduct residue
  rw [hd, ← he, prod_union hj, mul_assoc, ← mul_prod_erase I (fun l => ∏ j ∈ S \ I, (x l - z*x j) / (x l - x j)) hi]

/-- Double counting: the sum over i ∈ S and d-element subsets I of
S ∖ {i} of f(i, I) equals the sum over (d+1)-element subsets J of S and
i ∈ J of f(i, J ∖ {i}). -/
theorem sum_marked (S : Finset ι) (d : ℕ) (f : ι → Finset ι → QQt) :
    (∑ i ∈ S, ∑ I ∈ (S.erase i).powersetCard d, f i I) =
      ∑ J ∈ S.powersetCard (d+1), ∑ i ∈ J, f i (J.erase i) := by
  calc
    _ = ∑ i ∈ S, ∑ J ∈ S.powersetCard (d+1) with i ∈ J, f i (J.erase i) := by
      refine sum_congr rfl fun i hi => ?_
      refine sum_bij' (fun I _ => insert i I) (fun J _ => J.erase i) ?_ ?_ ?_ ?_ ?_
      · intro I hI
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hI
        have ht : i ∉ I := fun h => notMem_erase i S (hs h)
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hs.trans (erase_subset i S)),
          by rw [card_insert_of_notMem ht,hc]⟩, mem_insert_self _ _⟩
      · intro J hJ
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hJ).1
        exact mem_powersetCard.mpr ⟨erase_subset_erase i hs, by
          rw [card_erase_of_mem (mem_filter.mp hJ).2,hc,Nat.add_sub_cancel]⟩
      · intro I hI
        exact erase_insert (fun h => notMem_erase i S ((mem_powersetCard.mp hI).1 h))
      · intro J hJ
        exact insert_erase (mem_filter.mp hJ).2
      · intro I hI
        rw [erase_insert (fun h => notMem_erase i S ((mem_powersetCard.mp hI).1 h))]
    _ = _ := by
      refine sum_comm' fun i J => ?_
      simp only [mem_filter]
      exact ⟨fun h => h.2.symm, fun h => ⟨(mem_powersetCard.mp h.2).1 h.1,h.symm⟩⟩

/-- Inversion formula (4) of the source note. For an injective alphabet of
nonzero letters, a function f on finite sets of letters and d ≤ |S|,

    I_{|S|,d}(k ↦ P_k(S)) = ∑_{I ⊆ S, |I| = d} Π_S(I) f(S ∖ I).

The terminal function may depend arbitrarily on the remaining alphabet.
The proof is by induction on d. It uses `invert_positions`, regroups by
the selected set J with `sum_marked` and `cross_erase`, and applies
`residue_sum`: η ∑_{i ∈ J} ρ_J(i) = 1 − z^|J| cancels the factor
1 − z^(d+1). -/
theorem subset_inversion (hx : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (f : Finset ι → QQt) {d : ℕ} (hd : d ≤ S.card) :
    invertBlock S.card d (fun k => positions x f k S) =
      ∑ I ∈ S.powersetCard d, crossProduct x S I * f (S \ I) := by
  induction d generalizing S with
  | zero => simp [invertBlock_zero, positions, crossProduct]
  | succ d ih =>
    apply mul_left_cancel₀ (one_sub_z_ne (by omega : 0 < d+1))
    rw [invert_positions x f S hd]
    have he (i : ι) (hi : i ∈ S) :
        eta * residue z x S i *
          invertBlock (S.erase i).card d (fun k => positions x f k (S.erase i)) =
        ∑ I ∈ (S.erase i).powersetCard d,
          eta * residue z x S i * (crossProduct x (S.erase i) I * f (S.erase i \ I)) := by
      rw [ih (by rw [card_erase_of_mem hi]; omega), mul_sum]
    rw [sum_congr rfl he, sum_marked, mul_sum]
    refine sum_congr rfl fun I hI => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hI
    have hh := residue_sum z hx hn I
    rw [hc] at hh
    rw [← hh, mul_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have ht : S.erase i \ I.erase i = S \ I := by
      ext j
      by_cases h : j = i <;> simp [h, hi]
    rw [ht, ← mul_assoc, mul_assoc eta, cross_erase x hs hi]
    unfold eta
    ring

/-- For d ≤ n, n d − C(d+1,2) = C(d,2) + d(n − d). The exponent
E(n,d) := n d − C(d+1,2) of the block formula (1) counts the unordered
pairs of selected letters and the pairs of a selected and an unselected
letter. -/
theorem blockExponent {n d : ℕ} (h : d ≤ n) :
    n*d - (d+1).choose 2 = d.choose 2 + d*(n-d) := by
  have hh : d*d = d + 2 * d.choose 2 := by
    clear h
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change (d+1)*(d+1) = d+1 + 2 * (d + d.choose 2)
      nlinarith
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_sub, Nat.mul_comm d n]
  have he := Nat.mul_le_mul_right d h
  change n*d - (d + d.choose 2) = d.choose 2 + (n*d - d*d)
  omega

/-- For the letters yⱼ := u^(aⱼ) Xⱼ on the full index set {0, …, n−1} and a
subset I,

    z^(−E(n,|I|)) Π(I) = σ_X(a, I)
      = β^C(|I|,2) ∏_{j ∈ I} ∏_{l ∉ I} (y_l − β yⱼ)/(y_l − yⱼ).

The proof uses (y_l − β yⱼ)/(y_l − yⱼ) = β (yⱼ − z y_l)/(yⱼ − y_l) and
`blockExponent`. -/
theorem crossProduct_shift {n : ℕ} (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) :
    (z ^ (n * I.card - (I.card + 1).choose 2))⁻¹ *
      crossProduct (fun i => u ^ a i * X i) univ I = shiftCoeff X a I := by
  let y (i : Fin n) := u ^ a i * X i
  have hb : beta * z = 1 := by
    rw [beta,z]
    field_simp [macT_ne_zero,macQ_ne_zero]
  have hg (i j : Fin n) :
      (y j - beta * y i) / (y j - y i) = beta * ((y i - z*y j) / (y i - y j)) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← mul_div_assoc, mul_sub, ← mul_assoc beta z, hb, one_mul]
  have hβ : z⁻¹ = beta := by rw [z, inv_div, beta]
  have hc : (Iᶜ).card = n - I.card := by simp [card_compl]
  have hh : (univ : Finset (Fin n)) \ I = Iᶜ := by ext; simp
  have hn : I.card ≤ n := by simpa using card_le_univ I
  rw [blockExponent hn, ← inv_pow, hβ, pow_add, crossProduct, hh]
  change _ = beta ^ I.card.choose 2 * ∏ i ∈ I, ∏ j ∈ Iᶜ, (y j - beta * y i) / (y j - y i)
  simp only [hg, prod_mul_distrib, prod_const, hc, ← pow_mul]
  rw [Nat.mul_comm I.card (n-I.card), mul_assoc]

/-- One block acts as one elementary shift. Let the letters
yⱼ := u^(aⱼ) Xⱼ be pairwise distinct and nonzero and let d ≤ n. Take the
transform P_k on the full alphabet {0, …, n−1} with terminal function
S ↦ f(Sᶜ), so that f is evaluated at the set of selected letters. Then

    z^(−E(n,d)) I_{n,d}(k ↦ P_k({0, …, n−1})) = ∑_{|I| = d} σ_X(a, I) f(I).

This follows from `subset_inversion` and `crossProduct_shift`. -/
theorem elementary_shift {n d : ℕ} (X : Fin n → QQt) (a : Fin n → ℕ)
    (hx : Function.Injective (fun i => u ^ a i * X i)) (hn : ∀ i, u ^ a i * X i ≠ 0)
    (hd : d ≤ n) (f : Finset (Fin n) → QQt) :
    (z ^ (n*d - (d+1).choose 2))⁻¹ * invertBlock n d
      (fun k => positions (fun i => u ^ a i * X i) (fun S => f Sᶜ) k univ) =
      ∑ I ∈ univ.powersetCard d, shiftCoeff X a I * f I := by
  have hu : (univ : Finset (Fin n)).card = n := by simp
  have ht := subset_inversion hx hn (fun S => f Sᶜ) (S := univ) (d := d) (by omega)
  rw [hu] at ht
  rw [ht, mul_sum]
  refine sum_congr rfl fun I hi => ?_
  have he : (univ : Finset (Fin n)) \ I = Iᶜ := by ext; simp
  rw [he, compl_compl, ← mul_assoc, ← (mem_powersetCard.mp hi).2, crossProduct_shift]
end MacdonaldFlow.Kernel
