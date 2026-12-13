import StanleyConj.SmoothHornCount
import StanleyConj.SmoothHornSplit

/-!
# Detection in one of the two orientations

This proves Lemma 3 of §2 in `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026).
The flag version of the argument combines the first row block with the
second column block. Its deficit of equations is strictly positive when
both inputs are nonempty.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn

open YoungDiagram Flags
variable {μ ν lam ρ : YoungDiagram} {m h r w : ℕ}

/-- The upper right block uses the plus perturbation for the row
multiplicities and the minus perturbation for the column multiplicities. -/
theorem mixed_boxes {ι κ : Type}
    (u : ι ≃ Fin r) (U : ι ⊕ ι ≃ Fin (r+r)) (v : κ ≃ Fin w) (V : κ ⊕ κ ≃ Fin (w+w))
    {e : Side → Equiv.Perm (ι ⊕ ι)} {f : Side → Equiv.Perm (κ ⊕ κ)}
    (ha : μ.size < m) (hb : ν.size < m) (ha' : μ.size < h) (hb' : ν.size < h)
    (he : Aligned u U e μ ν lam m)
    (hf : Aligned v V f μ.transpose ν.transpose lam.transpose h) :
    mixed (boxes U V (dilate (m+m) (h+h) μ) (dilate (m+m) (h+h) ν)
      (dilate (m+m) (h+h) lam)) e f =
      boxes u v (dilate (m+ν.size) (h-ν.size) μ) (dilate (m-μ.size) (h+μ.size) ν)
        (dilate m h lam) := by
  obtain ⟨⟨e₁,-⟩,⟨e₂,-⟩,⟨e₃,-⟩⟩ := he
  obtain ⟨⟨-,f₁⟩,⟨-,f₂⟩,⟨-,f₃⟩⟩ := hf
  simp only [size_transpose] at f₁ f₂
  funext s i j
  cases s <;> simp only [mixed, boxes, mem_labels (by omega : 0 < m+m) (by omega : 0 < h+h),
    mem_labels (by omega : 0 < m+ν.size) (by omega : 0 < h-ν.size),
    mem_labels (by omega : 0 < m-μ.size) (by omega : 0 < h+μ.size),
    mem_labels (by omega : 0 < m) (by omega : 0 < h), e₁, e₂, e₃, f₁, f₂, f₃]

/-- The number of unknowns exceeds the number of equations in the mixed
block by `a * b * (a+b)`. Both input sizes must be positive. -/
theorem deficit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a < m) (hb' : b < h) :
    (h-b) * ((m+b) * a) + (h+a) * ((m-a) * b) < h * (m * (a+b)) := by
  have he : (h-b) * ((m+b) * a) + (h+a) * ((m-a) * b) + a*b*(a+b) =
      h * (m * (a+b)) := by
    zify [ha'.le, hb'.le]
    ring
  exact he ▸ Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos ha hb) (by omega))

/-- The two positive perturbations in one orientation both fit inside
the stretched output. In particular their widths fit in its ambient rank. -/
theorem width_bounds (hs : lam.size = μ.size + ν.size) (ho : Opposite μ ν lam h)
    (hw : lam.rowLen 0 ≤ w) :
    (h+ν.size) * μ.rowLen 0 ≤ h*w ∧ (h-μ.size) * ν.rowLen 0 ≤ h*w ∧
    (h-ν.size) * μ.rowLen 0 ≤ h*w ∧ (h+μ.size) * ν.rowLen 0 ≤ h*w := by
  obtain ⟨ha,hb,hp,hn⟩ := ho
  obtain ⟨hs₁,hs₂⟩ := opposite_sizes hs ha.le hb.le
  have hl : Fits lam.length (h*w) (stretch h lam) :=
    ⟨length_stretch_le _ _, by rw [rowLen_stretch]; exact Nat.mul_le_mul_left h hw⟩
  obtain ⟨hp₁,hp₂⟩ := fits_of_positive hs₁ hp hl
  obtain ⟨hn₁,hn₂⟩ := fits_of_positive hs₂ hn hl
  simpa only [rowLen_stretch] using And.intro hp₁.2 (And.intro hp₂.2 (And.intro hn₁.2 hn₂.2))

/-- Separate bounds on the numbers of repeated rows and columns suffice
for membership in the mixed rectangle. -/
theorem fits_of_bounds {p q : ℕ} (hr : p * ρ.length ≤ r) (hw : q * ρ.rowLen 0 ≤ w) :
    Fits r w (dilate p q ρ) := by
  have hf := fits_dilate p q (show Fits ρ.length (ρ.rowLen 0) ρ from ⟨le_rfl,le_rfl⟩)
  exact ⟨hf.1.trans hr, hf.2.trans hw⟩

/-- The two independently obtained row and column splits of a
multiplicity-one dilation force a transverse realization of the mixed
pattern. The output must then have at most the total input size. -/
theorem mixed_size_le (hr : 0 < r) (hw : 0 < w) (hl : Fits r w lam)
    (hs : lam.size = μ.size + ν.size) (hc : lrCoeff μ ν lam = 1)
    (hx : Opposite μ ν lam h) (hy : Opposite μ.transpose ν.transpose lam.transpose m) :
    (dilate m h lam).size ≤ (dilate (m+ν.size) (h-ν.size) μ).size +
      (dilate (m-μ.size) (h+μ.size) ν).size := by
  -- Put the two perturbations in rectangles of the same size after transposing.
  have ht : Fits w r lam.transpose := by
    simpa only [Fits, length, colLen_transpose, rowLen_transpose] using
      (And.intro hl.2 hl.1)
  have hs' : lam.transpose.size = μ.transpose.size + ν.transpose.size := by
    simp only [size_transpose, hs]
  have ha := hx.1
  have hb := hx.2.1
  have ha' : μ.size < m := by simpa only [size_transpose] using hy.1
  have hb' : ν.size < m := by simpa only [size_transpose] using hy.2.1
  have mPos : 0 < m := Nat.zero_lt_of_lt ha'
  have hPos : 0 < h := Nat.zero_lt_of_lt ha
  have hTwoM : 0 < m + m := Nat.add_pos_left mPos _
  have hTwoH : 0 < h + h := Nat.add_pos_left hPos _
  -- The two copies of each index set give the row and column blocks.
  let u := Equiv.refl (Fin (m*r))
  let v := Equiv.refl (Fin (h*w))
  let U : Fin (m*r) ⊕ Fin (m*r) ≃ Fin (m*r+m*r) := finSumFinEquiv
  let V : Fin (h*w) ⊕ Fin (h*w) ≃ Fin (h*w+h*w) := finSumFinEquiv
  obtain ⟨⟨e, he⟩, ha₁, ha₂⟩ := blocks u U V (Nat.add_mul h h w).symm hl
    (Nat.mul_pos mPos hr) (Nat.mul_pos hTwoH hw) hs hy
  obtain ⟨⟨f, hf⟩, hb₁, hb₂⟩ := blocks v V U (Nat.add_mul m m r).symm ht
    (Nat.mul_pos hPos hw) (Nat.mul_pos hTwoM hr) hs' (by simpa only [transpose_transpose] using hx)
  have hrow := split_of_aligned u U V ha' hb' hTwoH he
  have hcol := split_of_aligned v V U (by simpa only [size_transpose] using ha)
    (by simpa only [size_transpose] using hb) hTwoM hf
  -- Multiplicity one lets us combine the row flags of one split with the
  -- column flags of the other. Restrict this pair to the upper right block.
  have hbig : Fits (m*r+m*r) (h*w+h*w) (dilate (m+m) (h+h) lam) := by
    simpa only [Nat.add_mul] using fits_dilate (m+m) (h+h) hl
  have hc' := one_dilate hTwoM hTwoH hc
  have hs'' := (lrCoeff_eq_one_size hc').symm
  obtain ⟨hμ, hν⟩ := fits_of_positive hs'' (by rw [hc']; exact zero_lt_one) hbig
  have hrec := recombines_of_one U V (by positivity) (by positivity) hμ hν hbig hs'' hc'
  have hmix := mixed_of_splits (f := f) hrec hrow
    (by simpa only [swap_boxes, transpose_dilate hTwoM hTwoH] using hcol)
    (common_flags ha₁ ha₂) (common_flags hb₁ hb₂)
  rw [mixed_boxes u U v V ha' hb' ha hb he hf] at hmix
  -- A transverse block has at least as many equations as unknowns.
  obtain ⟨-,-,hw₁,hw₂⟩ := width_bounds hs hx hl.2
  obtain ⟨hr₁,hr₂,-⟩ := width_bounds hs' hy ht.2
  simp only [size_transpose, rowLen_transpose] at hr₁ hr₂
  exact size_le_of_realized u v (fits_of_bounds hr₁ hw₁) (fits_of_bounds hr₂ hw₂)
    (fits_dilate m h hl) hmix

/-- A nonempty output supplies the positive rank required for the
Horn criterion, also after changing coordinate orientations. -/
theorem length_pos (h : 0 < ρ.size) : 0 < ρ.length := by
  by_contra! he
  rw [eq_bot_of_length_zero (Nat.eq_zero_of_le_zero he)] at h
  exact (lt_irrefl 0) h

/-- At Schur multiplicity one, size matching and nonvanishing give
membership of the monomial triple in the reduced union. This is the
use of Statement `F_K` in both the Horn test and the induction. -/
theorem onUnion_of_one (hc : lrCoeff μ ν lam = 1) : OnUnion μ ν lam :=
  onUnion_of_lrCoeff (lrCoeff_eq_one_size hc).symm (by rw [hc]; exact one_ne_zero)

/-- Lemma 3 of §2. For two nonempty inputs of multiplicity one, some
tight Horn inequality detects the relative translation, either in the
given orientation or in the transposed orientation. -/
theorem detecting_or_transpose (ha : 0 < μ.size) (hb : 0 < ν.size)
    (hc : lrCoeff μ ν lam = 1) : Detecting μ ν lam ∨
      Detecting μ.transpose ν.transpose lam.transpose := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
  have hc' := (gutschwager2011_sec_2_conjugation μ ν lam).trans hc
  have hs' := (lrCoeff_eq_one_size hc').symm
  have hr : 0 < lam.length := length_pos (by omega)
  have hw : 0 < lam.transpose.length := length_pos (by rw [size_transpose]; omega)
  by_contra! he
  obtain ⟨h, hx⟩ := exists_opposite hs (onUnion_of_one hc) hr he.1
  obtain ⟨m, hy⟩ := exists_opposite hs' (onUnion_of_one hc') hw he.2
  have hm : μ.size < m := by simpa only [size_transpose] using hy.1
  have hle := mixed_size_le hr hw ⟨le_rfl, by rw [length, colLen_transpose]⟩ hs hc hx hy
  simp only [size_dilate, hs] at hle
  exact (deficit ha hb hm hx.2.1).not_ge hle

/-- At a multiplicity-one triple with nonempty inputs, relative horizontal
translation is outside the union tangent space in at least one orientation.
This is the tangent hypothesis of the separation step in §3. -/
theorem obstruction_or_transpose (ha : 0 < μ.size) (hb : 0 < ν.size)
    (hc : lrCoeff μ ν lam = 1) :
    relativeX μ ν lam μ.size ν.size ∉ WGA.tanAt (unionIdeal μ ν lam) 0 ∨
      relativeX μ.transpose ν.transpose lam.transpose μ.transpose.size ν.transpose.size ∉
        WGA.tanAt (unionIdeal μ.transpose ν.transpose lam.transpose) 0 := by
  rcases detecting_or_transpose ha hb hc with h | h
  · exact Or.inl (h.not_tangent (lrCoeff_eq_one_size hc).symm (onUnion_of_one hc))
  · have hc' := (gutschwager2011_sec_2_conjugation μ ν lam).trans hc
    exact Or.inr (h.not_tangent (lrCoeff_eq_one_size hc').symm (onUnion_of_one hc'))

end UnionCorr.StanleySmooth.Horn
