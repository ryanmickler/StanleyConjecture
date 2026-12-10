import StanleyConj.GenTangentConeDefs

/-!
# Characters of the torus and the hook weights of a box

This file defines the characters of the torus `𝕋 = (ℂ^×)^2`, the weights of the two tangent
directions at a box of a partition, and the character of the tangent space of the Hilbert scheme
at `I_ρ`, with the identities on monomials used to sum them. It is general material, for every
partition and every triple. The torus acts on `ℂ^2` with the characters `ε₁` and `ε₂`, and
`wt2 d e = d ε₁ + e ε₂` (`GenTangentConeDefs.lean`).

**Sources.** H. Nakajima, *Lectures on Hilbert schemes of points on surfaces*, University Lecture
Series 18, American Mathematical Society (1999), Proposition 5.8, p. 67, for `tanChar`. The
identities on monomials are elementary.

* In the namespace `UnionCorr`: `Char`, the characters of
  `𝕋` (Laurent polynomials in `u = e^{ε₁}`, `v = e^{ε₂}`); `ex w = e^w`; `conj` (`u`, `v`
  inverted); `qChar S = Σ_{(r, c) ∈ S} u^c v^r`; the weights `uW ρ b = U_b = (a + 1) ε₁ - l ε₂` and
  `lW ρ b = -L_b = -a ε₁ + (l + 1) ε₂` of a box `b` with arm `a` and leg `l`; and
  `tanChar ρ = Σ_{b ∈ ρ} (e^{U_b} + e^{-L_b})`, the character of the tangent space of the Hilbert
  scheme at `I_ρ`.
* In the namespace `UnionCorr.Table`: the
  monomials `M a b = u^a v^b` and their identities, and `sum_cells_rows` (a sum over the boxes of
  a partition, by rows).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

open Classical

/-! ## Characters -/

/-- The weight `U_b = (a + 1) ε₁ - l ε₂` of a box. -/
def uW (ρ : YoungDiagram) (c : ℕ × ℕ) : TBasis →₀ ℤ := wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ))

/-- The weight `-L_b = -a ε₁ + (l + 1) ε₂` of a box. -/
def lW (ρ : YoungDiagram) (c : ℕ × ℕ) : TBasis →₀ ℤ := wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)

/-- Characters of `𝕋`: Laurent polynomials in `u = e^{ε₁}`, `v = e^{ε₂}`. -/
abbrev Char := AddMonoidAlgebra ℤ (TBasis →₀ ℤ)

/-- `e^w`. -/
def ex (w : TBasis →₀ ℤ) : Char := AddMonoidAlgebra.single w 1

/-- `conj`: `u`, `v` inverted. -/
def conj (χ : Char) : Char := AddMonoidAlgebra.mapDomain (fun w => -w) χ

/-- `Q_S = Σ_{(r, c) ∈ S} u^c v^r`. -/
def qChar (S : Finset (ℕ × ℕ)) : Char := ∑ c ∈ S, ex (cellWt c)

/-- `ch(T_ρ) = Σ_{b ∈ ρ} (e^{U_b} + e^{-L_b})`, the character of the tangent space of the Hilbert
scheme at `I_ρ` (Nakajima, *Lectures*, Proposition 5.8, p. 67). The book prints
`Σ_s T₁^{l(s)+1} T₂^{-a(s)} + T₁^{-l(s)} T₂^{a(s)+1}`, where `l(s)` is the number of boxes to the
right of `s` and `a(s)` the number of boxes above `s` in the picture of p. 66, so `l(s)` is `arm`
and `a(s)` is `leg` here. With `T_i = e^{ε_i}` the printed sum is `tanChar`. The definition is the
formula, and the geometric statement is not formalized. -/
def tanChar (ρ : YoungDiagram) : Char := ∑ c ∈ ρ.cells, (ex (uW ρ c) + ex (lW ρ c))

end

namespace Table

open Classical

noncomputable section

/-! ## Monomials -/

/-- The monomial `u^a v^b`. -/
def M (a b : ℤ) : Char := ex (wt2 a b)

/-- If `a = a'` and `b = b'`, then `u^a v^b = u^{a'} v^{b'}`. -/
theorem M_congr {a a' b b' : ℤ} (ha : a = a') (hb : b = b') : M a b = M a' b' := by
  rw [ha, hb]

/-- `e^w · e^{w'} = e^{w + w'}`. -/
theorem ex_mul (w w' : TBasis →₀ ℤ) : ex w * ex w' = ex (w + w') := by
  simp [ex, AddMonoidAlgebra.single_mul_single]

/-- `u^a v^b · u^c v^d = u^{a+c} v^{b+d}`. -/
theorem M_mul (a b c d : ℤ) : M a b * M c d = M (a + c) (b + d) := by
  rw [M, M, ex_mul, wt2_add, M]

/-- The unit character is the monomial `u^0 v^0`. -/
theorem one_eq : (1 : Char) = M 0 0 := by
  have h : wt2 0 0 = 0 := by simp [wt2]
  rw [M, h]
  rfl

/-- `conj (u^a v^b) = u^{-a} v^{-b}`. -/
theorem conj_M (a b : ℤ) : conj (M a b) = M (-a) (-b) := by
  rw [M, M, ← wt2_neg]
  simp [conj, ex, AddMonoidAlgebra.mapDomain_single]

/-- `conj` of a finite sum of characters is the sum of their `conj`. -/
theorem conj_sum {ι : Type*} (s : Finset ι) (g : ι → Char) :
    conj (∑ i ∈ s, g i) = ∑ i ∈ s, conj (g i) :=
  map_sum (AddMonoidHom.mk' conj (AddMonoidAlgebra.mapDomain_add _)) g s

/-- `Q_S = Σ_{(r, c) ∈ S} u^c v^r`, written with the monomials `M c r`. -/
theorem qChar_eq (S : Finset (ℕ × ℕ)) : qChar S = ∑ b ∈ S, M b.2 b.1 := rfl

/-- The `j`-th power of the monomial `v = M 0 1` is the monomial `M 0 j = u^0 v^j`, for `j ∈ ℕ`. -/
theorem M_pow (j : ℕ) : M 0 1 ^ j = M 0 j := by
  induction j with
  | zero => rw [pow_zero, one_eq]; rfl
  | succ j ih =>
    rw [pow_succ, ih, M_mul]
    exact M_congr (by ring) (by push_cast; ring)

/-- `(1 - u) u^a v^b = u^a v^b - u^{a+1} v^b`. -/
theorem one_sub_u_mul (a b : ℤ) : (1 - M 1 0) * M a b = M a b - M (a + 1) b := by
  rw [sub_mul, one_mul, M_mul]
  congr 1
  exact M_congr (by ring) (by ring)

/-- `(1 - v) u^a v^b = u^a v^b - u^a v^{b+1}`. -/
theorem one_sub_v_mul (a b : ℤ) : (1 - M 0 1) * M a b = M a b - M a (b + 1) := by
  rw [sub_mul, one_mul, M_mul]
  congr 1
  exact M_congr (by ring) (by ring)

/-- `(1 - v⁻¹) u^a v^b = u^a v^b - u^a v^{b-1}`. -/
theorem one_sub_vinv_mul (a b : ℤ) : (1 - M 0 (-1)) * M a b = M a b - M a (b - 1) := by
  rw [sub_mul, one_mul, M_mul]
  congr 1
  exact M_congr (by ring) (by ring)

/-- For `a ≤ b` and `g : ℕ → A` with `A` an additive group,
`Σ_{a ≤ r < b} (g(r + 1) - g(r)) = g(b) - g(a)`. -/
theorem sum_Ico_tele {A : Type*} [AddCommGroup A] (g : ℕ → A) {a b : ℕ} (h : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (g (r + 1) - g r) = g b - g a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    abel

/-! ## Sums over boxes -/

section Sums

variable {A : Type*} [AddCommMonoid A]

/-- A sum over the boxes of a partition, by rows. -/
theorem sum_cells_rows (ρ : YoungDiagram) {R : ℕ} (hR : ρ.colLen 0 ≤ R) (g : ℕ × ℕ → A) :
    ∑ b ∈ ρ.cells, g b = ∑ r ∈ Finset.range R, ∑ c ∈ Finset.range (ρ.rowLen r), g (r, c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ρ.cells) (t := Finset.range R) (g := Prod.fst)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h : ρ.cells.filter (fun b => b.1 = r) =
        (Finset.range (ρ.rowLen r)).image fun c => (r, c) := by
      ext ⟨r', c⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨c, YoungDiagram.mem_iff_lt_rowLen.1 h1, rfl, rfl⟩
      · rintro ⟨c', h1, rfl, rfl⟩
        exact ⟨YoungDiagram.mem_iff_lt_rowLen.2 h1, rfl⟩
    rw [h, Finset.sum_image fun a _ b _ hab => (Prod.mk.inj hab).2]
  · rintro ⟨r, c⟩ hb
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hb
    rw [Finset.mem_range]
    exact lt_of_lt_of_le hb ((ρ.colLen_anti 0 c (Nat.zero_le c)).trans hR)

end Sums

end

end Table

end UnionCorr
