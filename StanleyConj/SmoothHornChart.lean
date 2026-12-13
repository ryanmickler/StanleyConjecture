import StanleyConj.SmoothHornRows

/-!
# The Horn constraints on the union chart

The chart-level argument of §1 of `notes/stanley_8_5/smoothness_and_8_5.md`
(11 December 2026) uses the vanishing ideal defining the reduced union. Its only
density step is isolated as `GraphDensity`.
-/

open MvPolynomial

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

variable {μ ν lam : YoungDiagram} {S : Type*} [CommRing S] {k : ℕ}

/-- Polynomial coordinates on the three ambient Hilbert charts. -/
abbrev Ambient (μ ν lam : YoungDiagram) := MvPolynomial (TVar μ ν lam) ℂ

/-- The universal coordinates of the first input chart. -/
def first (μ ν lam : YoungDiagram) : ChartVar μ → Ambient μ ν lam :=
  fun c => X (Sum.inl c)

/-- The universal coordinates of the second input chart. -/
def second (μ ν lam : YoungDiagram) : ChartVar ν → Ambient μ ν lam :=
  fun c => X (Sum.inr (Sum.inl c))

/-- The universal coordinates of the output chart. -/
def output (μ ν lam : YoungDiagram) : ChartVar lam → Ambient μ ν lam :=
  fun c => X (Sum.inr (Sum.inr c))

/-- A reduced point configuration in the output chart whose abscissas
and ordinates are separately distinct. The evaluation matrix is required
to be nonsingular in the given monomial basis. -/
def Separated (lam : YoungDiagram) (z : ChartVar lam → ℂ)
    (P : Cell lam → Fin 2 → ℂ) : Prop :=
  Function.Injective (fun i => P i 0) ∧ Function.Injective (fun i => P i 1) ∧
    (∀ i, pointIdeal lam z ≤ RingHom.ker (eval (P i))) ∧
    (evaluationMatrix lam P).det ≠ 0

/-- The ordered configurations on the disjoint graph used for the
resolvent tests. -/
def configurations (μ ν lam : YoungDiagram) :
    Set (Configuration lam (Ambient μ ν lam)) :=
  {p | ∃ z ∈ unionSet μ ν lam, p.base = eval z ∧ Separated lam (comp3 z) p.points}

/-- Polynomials vanishing on the disjoint graph with separated output
points vanish on the whole union chart. -/
def GraphDensity (μ ν lam : YoungDiagram) : Prop :=
  ∀ f : Ambient μ ν lam, (∀ z ∈ unionSet μ ν lam,
    ∀ P, Separated lam (comp3 z) P → eval z f = 0) → f ∈ unionIdeal μ ν lam

/-- A chart ideal with a support point has a nonempty diagram. -/
theorem origin_cell_of_support {ρ : YoungDiagram} {z : ChartVar ρ → ℂ} {P : Fin 2 → ℂ}
    (h : pointIdeal ρ z ≤ RingHom.ker (eval P)) : (0, 0) ∈ ρ.cells := by
  by_contra h0
  have hI : (1 : Plane) ∈ pointIdeal ρ z := by
    apply Ideal.subset_span
    change evalPair _ _ (1 : Plane) = 0
    apply Matrix.ext
    intro b _
    exact (h0 (ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) b.2)).elim
  have he := RingHom.mem_ker.mp (h hI)
  simp at he

/-- Ordered tuples on the disjoint graph give valid determinant tests for
every choice of input rows. Each point annihilates one entire input ideal
since the kernel of evaluation is prime. -/
theorem valid_row_tests (μ ν lam : YoungDiagram) (s t : Fin k → ℕ) :
    ValidTests (tuples k (configurations μ ν lam))
      (fun i => rowRelation μ (first μ ν lam) (s i))
      (fun i => rowRelation ν (second μ ν lam) (t i)) := by
  rintro _ ⟨p, ⟨z, hz, hp, hx, hy, hP, _⟩, j, rfl⟩
  constructor
  · intro hinj i l he
    have hij : j i = j l := hx he
    exact hinj (congrArg (fun u => p.points u 1) hij)
  intro l
  have h := hP (j l)
  rw [hz.2.2.2.2, (RingHom.ker_isPrime _).inf_le] at h
  have h1 : p.base ∘ first μ ν lam = comp1 z := by
    funext i
    rw [hp]
    exact eval_X _
  have h2 : p.base ∘ second μ ν lam = comp2 z := by
    funext i
    rw [hp]
    exact eval_X _
  rcases h with h | h
  · left
    intro i
    exact atPoint_rowRelation p.base (first μ ν lam) (h1.symm ▸ hz.1)
      (origin_cell_of_support h) (p.points (j l)) (by rw [h1]; exact h) (s i)
  · right
    intro i
    exact atPoint_rowRelation p.base (second μ ν lam) (h2.symm ▸ hz.2.1)
      (origin_cell_of_support h) (p.points (j l)) (by rw [h2]; exact h) (t i)

/-- A specialization through the union ideal with fixed monomial output
detects the selected rectangle coefficients by interpolation on the
separated disjoint graph. -/
theorem detects_on_union (hd : GraphDensity μ ν lam)
    (φ : Ambient μ ν lam →+* S) (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ)
    (h0 : φ ∘ output μ ν lam = 0) (hlam : (0, 0) ∈ lam.cells)
    (b r : Fin k → ℕ) (hbr : ∀ j, (r j, b j) ∈ lam) :
    Detects (tuples k (configurations μ ν lam)) φ b r := by
  refine detects_of_interpolation _ (output μ ν lam) φ h0 ?_ ?_ b r hbr
  · intro a ha
    apply RingHom.mem_ker.mp
    apply hφ
    apply hd
    intro z hz P hP
    exact ha ⟨eval z, P⟩ ⟨z, hz, rfl, hP⟩
  · rintro p ⟨z, hz, hp, _, _, hP, hdet⟩
    have h3 : p.base ∘ output μ ν lam = comp3 z := by
      funext i
      rw [hp]
      exact eval_X _
    refine ⟨_, interpolates_of_points (output μ ν lam) p ?_ hlam ?_ hdet⟩
    · rw [h3]
      exact hz.2.2.1
    · rw [h3]
      exact hP

/-- The sum of the selected widths in `ρ` for the subset encoded by `α`,
in decreasing row order. -/
def width (k : ℕ) (ρ α : YoungDiagram) : ℕ :=
  ∑ i, ρ.rowLen (rows k α i)

/-- The three subsets encoded by the index partitions give a Horn
inequality in rank `n`. Boundedness is in zero-based row indices. -/
def Indices (k n : ℕ) (α β γ : YoungDiagram) : Prop :=
  0 < k ∧ k < n ∧ α.length ≤ k ∧ β.length ≤ k ∧ γ.length ≤ k ∧
    (∀ j, rows k α j < n) ∧ (∀ j, rows k β j < n) ∧ (∀ j, rows k γ j < n) ∧
    0 < lrCoeff α β γ

/-- At a first-order union point with fixed monomial output and translated
inputs, every Horn inequality holds. At equality the signed sum of the
input translations is zero. The translation speeds are `c` and `-a`. -/
theorem constraints_on_union [Nontrivial S] (hd : GraphDensity μ ν lam)
    (φ : Ambient μ ν lam →+* S) (ι : ℚ →+* S)
    (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ) (a c : ℕ)
    (ε : S) (hsq : ε ^ 2 = 0) (hε : Function.Injective (fun t : ℕ => t • ε))
    (h1 : φ ∘ first μ ν lam = shiftX μ (c • ε))
    (h2 : φ ∘ second μ ν lam = shiftX ν (-(a • ε)))
    (h3 : φ ∘ output μ ν lam = 0)
    {α β γ : YoungDiagram} (h : Indices k lam.length α β γ) :
    width k lam γ ≤ width k μ α + width k ν β ∧
      (width k lam γ = width k μ α + width k ν β →
        c * width k μ α = a * width k ν β) := by
  obtain ⟨hk, hn, hα, hβ, hγ, _, _, hK, hlr⟩ := h
  have hlam : (0, 0) ∈ lam.cells :=
    YoungDiagram.mem_iff_lt_colLen.mpr (lt_trans hk hn)
  let b := fun j => lam.rowLen (rows k γ j) - 1
  have hpos (j : Fin k) : 0 < lam.rowLen (rows k γ j) :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (hK j))
  have hb (j : Fin k) : (rows k γ j, b j) ∈ lam :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt (hpos j) Nat.one_pos)
  have hs (n : ℕ) : (n • ε) ^ 2 = 0 := by
    rw [nsmul_eq_mul, mul_pow, hsq, mul_zero]
  have he := constraints_of_tests _ φ ι α β γ hα hβ hγ hlr.ne' b
    (fun i => μ.rowLen (rows k α i)) (fun i => ν.rowLen (rows k β i))
    (detects_on_union hd φ hφ h3 hlam b _ hb) _ _
    (valid_row_tests μ ν lam (rows k α) (rows k β)) a c ε hε
    (fun i => isTranslatedRow_rowRelation φ _ _ (hs c) h1 (rows k α i))
    (fun i => isTranslatedRow_rowRelation φ _ _ (by rw [neg_sq, hs]) h2 (rows k β i))
  have hsum : ∑ i, (b i + 1) = width k lam γ :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hpos i)
  rw [hsum] at he
  exact he

end UnionCorr.StanleySmooth.Horn
