import StanleyConj.SmoothHornSupport
import StanleyConj.MonomialBasis

/-!
# Opposite perturbations in the Horn cone

This is the first step of §2, Lemma 3 of `notes/stanley_8_5/smoothness_and_8_5.md`
(11 December 2026). If every tight Horn inequality has zero relative translation weight,
one sufficiently large common stretch allows both opposite perturbations.
The bound here is uniform over the ranks and subsets in the Horn criterion.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

open YoungDiagram

variable {μ ν lam ρ : YoungDiagram} {k n : ℕ}

/-- Horizontal dilation, multiplying each row width by `s`. -/
def stretch (s : ℕ) (ρ : YoungDiagram) : YoungDiagram :=
  ofAntitone (fun i : Fin ρ.length => s * ρ.rowLen i)
    (fun i j h => Nat.mul_le_mul_left _ (ρ.rowLen_anti i j h))

/-- A horizontal dilation introduces no new positive rows. -/
theorem length_stretch_le (s : ℕ) (ρ : YoungDiagram) :
    (stretch s ρ).length ≤ ρ.length :=
  length_ofAntitone_le _ _

/-- Horizontal dilation multiplies all row lengths, including padded ones. -/
theorem rowLen_stretch (s : ℕ) (ρ : YoungDiagram) (i : ℕ) :
    (stretch s ρ).rowLen i = s * ρ.rowLen i := by
  by_cases hi : i < ρ.length
  · exact rowLen_ofAntitone _ _ ⟨i, hi⟩
  · have h := Nat.le_of_not_lt hi
    rw [rowLen_eq_zero_of_length_le ((length_stretch_le s ρ).trans h),
      rowLen_eq_zero_of_length_le h, mul_zero]

/-- The number of boxes is multiplied by the horizontal dilation factor. -/
theorem size_stretch (s : ℕ) (ρ : YoungDiagram) : (stretch s ρ).size = s * ρ.size := by
  rw [← sum_range_rowLen_of_length_le (length_stretch_le s ρ),
    size_eq_sum_rowLen ρ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => rowLen_stretch s ρ i

/-- A selected width sum is linear in the dilation factor. -/
theorem width_stretch (s k : ℕ) (ρ α : YoungDiagram) :
    width k (stretch s ρ) α = s * width k ρ α := by
  simp only [width, rowLen_stretch, Finset.mul_sum]

/-- A uniform bound for the sum of any `k` selected widths with `k ≤ n`. -/
theorem width_le (hk : k ≤ n) (ρ α : YoungDiagram) :
    width k ρ α ≤ n * ρ.rowLen 0 := by
  have he := Finset.sum_le_card_nsmul Finset.univ
    (fun i : Fin k => ρ.rowLen (rows k α i)) (ρ.rowLen 0)
    (fun _ _ => ρ.rowLen_anti _ _ (Nat.zero_le _))
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right _ hk)

/-- A detecting index triple is tight and its first-order equation
excludes the relative translation of the two inputs. -/
def Detecting (μ ν lam : YoungDiagram) : Prop :=
  ∃ (k : ℕ) (α β γ : YoungDiagram), Indices k lam.length α β γ ∧
    width k lam γ = width k μ α + width k ν β ∧
    ν.size * width k μ α ≠ μ.size * width k ν β

/-- Detection removes the relative translation from the Zariski tangent
space of the monomial union point. -/
theorem Detecting.not_tangent (h : Detecting μ ν lam)
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) :
    relativeX μ ν lam μ.size ν.size ∉ WGA.tanAt (unionIdeal μ ν lam) 0 := by
  obtain ⟨_, _, _, _, hi, he, hw⟩ := h
  exact tangent_obstruction hs hon hi he hw

/-- With no detecting index, each tight Horn inequality has zero relative
translation weight. -/
theorem balanced_of_not_detecting (h : ¬Detecting μ ν lam) {α β γ : YoungDiagram}
    (hi : Indices k lam.length α β γ)
    (he : width k lam γ = width k μ α + width k ν β) :
    ν.size * width k μ α = μ.size * width k ν β :=
  by_contra fun hw => h ⟨k, α, β, γ, hi, he, hw⟩

/-- The two perturbed sums obey the same lower bound. A strict inequality
has integral slack at least one, so after dilation it absorbs either loss.
At equality the two correction terms cancel. -/
theorem opposite_bounds {m n d a b s : ℕ}
    (hle : d ≤ m + n) (ht : d = m + n → b * m = a * n)
    (ha : a * n ≤ s) (hb : b * m ≤ s) :
    s * d ≤ (s + b) * m + (s - a) * n ∧ s * d ≤ (s - b) * m + (s + a) * n := by
  rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul, Nat.add_mul]
  rcases hle.eq_or_lt with he | hlt
  · have h := ht he
    rw [he, Nat.mul_add]
    omega
  · have h := Nat.mul_le_mul_left s hlt
    rw [Nat.mul_succ, Nat.mul_add] at h
    omega

/-- For a sufficiently large stretch the two perturbations preserve the
trace equality of the spectral triple. -/
theorem opposite_sizes (hs : lam.size = μ.size + ν.size) {s : ℕ}
    (ha : μ.size ≤ s) (hb : ν.size ≤ s) :
    (stretch s lam).size =
      (stretch (s + ν.size) μ).size + (stretch (s - μ.size) ν).size ∧
    (stretch s lam).size =
      (stretch (s - ν.size) μ).size + (stretch (s + μ.size) ν).size := by
  simp only [size_stretch, hs, Nat.add_mul, Nat.sub_mul, Nat.mul_add]
  have h1 := Nat.mul_le_mul_right ν.size ha
  have h2 := Nat.mul_le_mul_right μ.size hb
  rw [Nat.mul_comm ν.size μ.size] at h2 ⊢
  omega

/-- The stretch `s` admits both opposite perturbations of the input widths
while the output is dilated by `s` itself. Both input factors stay positive. -/
def Opposite (μ ν lam : YoungDiagram) (s : ℕ) : Prop :=
  μ.size < s ∧ ν.size < s ∧
    0 < lrCoeff (stretch (s + ν.size) μ) (stretch (s - μ.size) ν) (stretch s lam) ∧
    0 < lrCoeff (stretch (s - ν.size) μ) (stretch (s + μ.size) ν) (stretch s lam)

/-- If none of the tight Horn inequalities detects translation, both
opposite perturbations are Schur positive. We use the rank of the output
for the two applications of Fulton's criterion. -/
theorem exists_opposite (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    (hn : 0 < lam.length) (h : ¬Detecting μ ν lam) :
    ∃ s, Opposite μ ν lam s := by
  let s := μ.size * (lam.length * ν.rowLen 0) +
    ν.size * (lam.length * μ.rowLen 0) + μ.size + ν.size + 1
  have ha : μ.size < s := by unfold s; omega
  have hb : ν.size < s := by unfold s; omega
  have hbnd {k : ℕ} {α β γ : YoungDiagram} (hi : Indices k lam.length α β γ) :
      s * width k lam γ ≤ (s + ν.size) * width k μ α + (s - μ.size) * width k ν β ∧
      s * width k lam γ ≤ (s - ν.size) * width k μ α + (s + μ.size) * width k ν β := by
    apply opposite_bounds (horn_inequality hs hon hi) (balanced_of_not_detecting h hi)
    · exact (Nat.mul_le_mul_left μ.size (width_le hi.2.1.le ν β)).trans (by unfold s; omega)
    · exact (Nat.mul_le_mul_left ν.size (width_le hi.2.1.le μ α)).trans (by unfold s; omega)
  obtain ⟨hm, hv⟩ := Isospectral.diagrams_le_of_onUnion hs hon
  have hm' (t) := (length_stretch_le t μ).trans (length_le_of_le hm)
  have hv' (t) := (length_stretch_le t ν).trans (length_le_of_le hv)
  obtain ⟨h₁, h₂⟩ := opposite_sizes hs ha.le hb.le
  refine ⟨s, ha, hb, ?_, ?_⟩
  · apply (horn_criterion hn (hm' _) (hv' _) (length_stretch_le s lam) h₁).mpr
    intro k α β γ hi
    simp only [width_stretch]
    exact (hbnd hi).1
  · apply (horn_criterion hn (hm' _) (hv' _) (length_stretch_le s lam) h₂).mpr
    intro k α β γ hi
    simp only [width_stretch]
    exact (hbnd hi).2

end UnionCorr.StanleySmooth.Horn
