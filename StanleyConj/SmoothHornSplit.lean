import StanleyConj.SmoothHornDilation

/-!
# The two positive blocks in one orientation

We implement the row split of §2 of `notes/stanley_8_5/smoothness_and_8_5.md`
(11 December 2026). Starting with the two perturbations of the transposed triple,
we transpose them back and dilate horizontally. The two resulting positive
triples give transverse patterns whose rows interleave on all three sides.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flags
open YoungDiagram

variable {ι κ : Type} {μ ν lam ρ : YoungDiagram} {p q m r w : ℕ}

/-- Indices beyond the last positive row or column all have the same
effect on membership. The two labels thus determine every dilated box. -/
theorem mem_labels (hp : 0 < p) (hq : 0 < q) {i j : ℕ} :
    (i,j) ∈ dilate p q ρ ↔ (label p ρ.length i, label q ρ.transpose.length j) ∈ ρ := by
  rw [mem_dilate hp hq]
  refine ⟨ρ.up_left_mem (min_le_left _ _) (min_le_left _ _), fun h => ?_⟩
  have hi : label p ρ.length i < ρ.length :=
    (mem_iff_lt_colLen.mp h).trans_le (ρ.colLen_anti _ _ (Nat.zero_le _))
  have hj : label q ρ.transpose.length j < ρ.transpose.length := by
    simpa only [length, colLen_transpose] using
      (mem_iff_lt_rowLen.mp h).trans_le (ρ.rowLen_anti _ _ (Nat.zero_le _))
  unfold label at *
  rw [min_eq_left (by omega : i / p ≤ ρ.length),
    min_eq_left (by omega : j / q ≤ ρ.transpose.length)] at h
  exact h

/-- Swapping the two flag spaces transposes all three diagrams. -/
theorem swap_boxes (u : ι ≃ Fin r) (v : κ ≃ Fin w) (μ ν lam : YoungDiagram) :
    swap (boxes u v μ ν lam) = boxes v u μ.transpose ν.transpose lam.transpose := by
  funext s i j
  cases s <;> simp [swap, boxes, mem_transpose]

/-- A block pairing of labels assigns the plus block to the first summand
and the minus block to the second summand. -/
def Match (u : ι ≃ Fin r) (U : ι ⊕ ι ≃ Fin (r+r))
    (e : Equiv.Perm (ι ⊕ ι)) (ρ : YoungDiagram) (m p q : ℕ) : Prop :=
  (∀ i, label (m+m) ρ.length (U (e (.inl i))) = label p ρ.length (u i)) ∧
  (∀ i, label (m+m) ρ.length (U (e (.inr i))) = label q ρ.length (u i))

/-- The plus and minus signs are interchanged on the second input.
The output has equal multiplicities in the two blocks. -/
def Aligned (u : ι ≃ Fin r) (U : ι ⊕ ι ≃ Fin (r+r))
    (e : Side → Equiv.Perm (ι ⊕ ι)) (μ ν lam : YoungDiagram) (m : ℕ) : Prop :=
  Match u U (e .left) μ m (m + ν.size) (m - ν.size) ∧
  Match u U (e .right) ν m (m - μ.size) (m + μ.size) ∧
  Match u U (e .out) lam m m m

/-- The box pattern for the first block of a row split with horizontal
dilation `q`. -/
def plus (u : ι ≃ Fin r) (v : κ ≃ Fin w) (μ ν lam : YoungDiagram) (m q : ℕ) :=
  boxes u v (dilate (m + ν.size) q μ) (dilate (m - μ.size) q ν) (dilate m q lam)

/-- The second block has the opposite perturbation. -/
def minus (u : ι ≃ Fin r) (v : κ ≃ Fin w) (μ ν lam : YoungDiagram) (m q : ℕ) :=
  boxes u v (dilate (m - ν.size) q μ) (dilate (m + μ.size) q ν) (dilate m q lam)

/-- Matching the original row labels suffices for the row split, even
in the presence of repeated row lengths and zero padding. -/
theorem split_of_aligned (u : ι ≃ Fin r) (U : ι ⊕ ι ≃ Fin (r+r)) (v : κ ≃ Fin w)
    {e : Side → Equiv.Perm (ι ⊕ ι)} (ha : μ.size < m) (hb : ν.size < m)
    (hq : 0 < q) (he : Aligned u U e μ ν lam m) :
    RowSplit (boxes U v (dilate (m+m) q μ) (dilate (m+m) q ν) (dilate (m+m) q lam))
      (plus u v μ ν lam m q) (minus u v μ ν lam m q) e := by
  obtain ⟨⟨e₁,e₂⟩,⟨e₃,e₄⟩,⟨e₅,e₆⟩⟩ := he
  constructor <;> intro s i j <;> cases s <;>
    simp only [boxes, plus, minus, mem_labels (by omega : 0 < m+m) hq,
      mem_labels (by omega : 0 < m+ν.size) hq, mem_labels (by omega : 0 < m-ν.size) hq,
      mem_labels (by omega : 0 < m+μ.size) hq, mem_labels (by omega : 0 < m-μ.size) hq,
      mem_labels (by omega : 0 < m) hq, e₁, e₂, e₃, e₄, e₅, e₆]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A positive triple of horizontally stretched transposes gives, after
transposing back, the bounds on the number of repeated rows and a
transverse realization after any further positive horizontal dilation. -/
theorem block_of_positive {x y : ℕ} (u : ι ≃ Fin (m * r)) (v : κ ≃ Fin (q * w))
    (hl : Fits r w lam) (hmr : 0 < m * r) (hqw : 0 < q * w)
    (hs : (stretch m lam.transpose).size =
      (stretch x μ.transpose).size + (stretch y ν.transpose).size)
    (hc : 0 < lrCoeff (stretch x μ.transpose) (stretch y ν.transpose)
      (stretch m lam.transpose)) :
    x * μ.length ≤ m*r ∧ y * ν.length ≤ m*r ∧
      Realized (boxes u v (dilate x q μ) (dilate y q ν) (dilate m q lam)) := by
  have h₁ : Fits w (m*r) (stretch m lam.transpose) := by
    refine ⟨(length_stretch_le _ _).trans ?_, ?_⟩
    · rw [length, colLen_transpose]
      exact hl.2
    · rw [rowLen_stretch, rowLen_transpose]
      exact Nat.mul_le_mul_left m hl.1
  obtain ⟨h₂,h₃⟩ := fits_of_positive hs hc h₁
  have h₄ : (dilate m q lam).size = (dilate x q μ).size + (dilate y q ν).size := by
    simp only [dilate, size_stretch, size_transpose] at hs ⊢
    rw [← Nat.mul_add, hs, Nat.mul_add]
  have h₅ : 0 < lrCoeff (dilate x q μ) (dilate y q ν) (dilate m q lam) := by
    apply positive_stretch q
    · simpa only [size_transpose] using hs
    · rw [gutschwager2011_sec_2_conjugation]
      exact hc
  have h₆ := fits_dilate m q hl
  obtain ⟨h₇,h₈⟩ := fits_of_positive h₄ h₅ h₆
  refine ⟨?_, ?_, realized_of_positive u v hmr hqw h₇ h₈ h₆ h₄ h₅⟩
  · simpa only [rowLen_stretch, rowLen_transpose, length] using h₂.2
  · simpa only [rowLen_stretch, rowLen_transpose, length] using h₃.2

/-- Both positive perturbations in the transposed orientation yield
the interleaving and the two realizable patterns needed for a row split. -/
theorem blocks {s : ℕ} (u : ι ≃ Fin (m*r)) (U : ι ⊕ ι ≃ Fin (m*r+m*r)) (v : κ ≃ Fin s)
    (he : s = q*w)
    (hl : Fits r w lam) (hmr : 0 < m*r) (hqw : 0 < q*w)
    (hs : lam.size = μ.size + ν.size) (ho : Opposite μ.transpose ν.transpose lam.transpose m) :
    (∃ e, Aligned u U e μ ν lam m) ∧
      Realized (plus u v μ ν lam m q) ∧ Realized (minus u v μ ν lam m q) := by
  subst s
  obtain ⟨ha,hb,hc,hd⟩ := ho
  have hs' : lam.transpose.size = μ.transpose.size + ν.transpose.size := by
    simp only [size_transpose, hs]
  obtain ⟨h₁,h₂⟩ := opposite_sizes hs' ha.le hb.le
  simp only [size_transpose] at ha hb hc hd h₁ h₂
  obtain ⟨hx,hy,hp⟩ := block_of_positive u v hl hmr hqw h₁ hc
  obtain ⟨hx',hy',hn⟩ := block_of_positive u v hl hmr hqw h₂ hd
  obtain ⟨a,hax⟩ := interleave u U (by omega) (by omega) (by omega : _ = m+m) hx hx'
  obtain ⟨b,hby⟩ := interleave u U (by omega) (by omega) (by omega : _ = m+m) hy hy'
  have hz := Nat.mul_le_mul_left m hl.1
  obtain ⟨c,hcz⟩ := interleave u U (by omega) (by omega) rfl hz hz
  let e : Side → Equiv.Perm (ι ⊕ ι)
    | .left => a
    | .right => b
    | .out => c
  exact ⟨⟨e,hax,hby,hcz⟩, hp, hn⟩

end UnionCorr.StanleySmooth.Horn.Flags
