import StanleyConj.ComplexEuler
import StanleyConj.UnionBallot

/-!
# Euler localization on the complex ballot locus

The ballot locus consists of the flags of submodules of the skew module whose
pivots satisfy the ballot condition. We define it here as a disjoint union of
charts, one for each ballot pivot grid of `UnionBallotCancel`. The coordinates
of a chart are the entries of a reduced echelon matrix for each stage. The
equations say that the stages are nested, that the right shift preserves each
stage and that the up shift sends each stage into the next. `chart_ext` proves
that a flag determines its coordinates in a given chart. Section 8 of
`notes/skew_flag_lr/reflection.md` (29 December 2026) proves on paper that the
charts cover the ballot locus. This is not proved in Lean.

`chi_chart` proves that each chart has Euler integral one, for the iterated
integral of `ComplexEuler`. The ballot grids also index the torus-fixed flags
(`fixedChartEquiv`), so the integral of the locus is the number of these flags
(`chiC_eq_card_fixed`) and equals the Littlewood–Richardson coefficient
(`lrCoeff_eq_chiC`).
-/

noncomputable section
namespace UnionCorr.Horizontal.Ballot
open YoungDiagram Windowing Finset
open scoped Classical

variable {μ ν lam : YoungDiagram} {n : ℕ}

/-- Basis cells in the skew module, with row zero at the bottom. -/
abbrev BoxIndex (μ lam : YoungDiagram) := ↥(skew μ lam)

/-- Row and column scaling parameters. -/
abbrev Torus := ℂˣ × ℂˣ

/-- Character of a basis vector. -/
def wt (t : Torus) (p : BoxIndex μ lam) : ℂˣ :=
  t.1 ^ p.val.1 * t.2 ^ p.val.2

/-- A stage and two distinct basis cells. Non-free entries are constrained
to zero. This gives the same coordinate space in each chart. -/
abbrev Slot (μ lam : YoungDiagram) (n : ℕ) :=
  Fin (n+1) × {p : BoxIndex μ lam × BoxIndex μ lam // p.1 ≠ p.2}

/-- Under diagonal rescaling the entry from pivot p to q is multiplied
by the weight of q divided by the weight of p. -/
def ratio (t : Torus) (s : Slot μ lam n) : ℂˣ :=
  wt t s.2.val.2 / wt t s.2.val.1

/-- A nontrivial difference of powers maps the complex units onto themselves. -/
theorem power_ratio {a b : ℕ} (h : a ≠ b) (u : ℂˣ) :
    ∃ z : ℂˣ, z^a / z^b = u := by
  have aux : ∀ i j : ℕ, j < i → ∀ v : ℂˣ, ∃ z : ℂˣ, z^i / z^j = v := by
    intro i j hij v
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (v : ℂ) (Nat.sub_pos_of_lt hij)
    have hn : z ≠ 0 := by
      intro he
      rw [he, zero_pow (Nat.sub_pos_of_lt hij).ne'] at hz
      exact v.ne_zero hz.symm
    refine ⟨Units.mk0 z hn, ?_⟩
    rw [div_eq_mul_inv, ← pow_sub _ hij.le]
    exact Units.ext (by simpa using hz)
  rcases lt_or_gt_of_ne h with hab | hab
  · obtain ⟨z,hz⟩ := aux b a hab u⁻¹
    exact ⟨z, by simpa using congrArg Inv.inv hz⟩
  · exact aux a b hab u

/-- Distinct cells differ in a row or column, so every slot character
attains every complex unit. -/
theorem ratio_onto (s : Slot μ lam n) (u : ℂˣ) : ∃ t, ratio t s = u := by
  rcases s with ⟨j,⟨⟨⟨⟨r,c⟩,hp⟩,⟨⟨a,b⟩,hq⟩⟩,hne⟩⟩
  by_cases h : a = r
  · have hb : b ≠ c := by
      intro he
      apply hne
      exact Subtype.ext (by simp [h,he])
    obtain ⟨z,hz⟩ := power_ratio hb u
    exact ⟨(1,z), by simpa [ratio,wt] using hz⟩
  · obtain ⟨z,hz⟩ := power_ratio h u
    exact ⟨(z,1), by simpa [ratio,wt] using hz⟩

/-- The pivot cells of the decreasing stage j are the cells still outside
the intermediate diagram. -/
def Pivot (A : Locus μ ν lam n) (j : Fin (n+1)) (p : BoxIndex μ lam) : Prop :=
  A.val p.val.1 j ≤ (p.val.2 : ℤ)

/-- Allowed off-pivot coordinates in the last-nonzero-pivot convention. -/
def FreeSlot (A : Locus μ ν lam n) (s : Slot μ lam n) : Prop :=
  let p := s.2.val.1
  let q := s.2.val.2
  Pivot A s.1 p ∧ ¬ Pivot A s.1 q ∧
    (q.val.1 < p.val.1 ∨ (q.val.1 = p.val.1 ∧ p.val.2 < q.val.2))

/-- Extend the off-diagonal entries by zero on the diagonal. -/
def entry (c : Slot μ lam n → ℂ) (j : Fin (n+1)) (p q : BoxIndex μ lam) :=
  if h : p ≠ q then c (j,⟨(p,q),h⟩) else 0

/-- The complex subspace at stage `j`: the graph over the pivot coordinates
with entries `c`. -/
def space (A : Locus μ ν lam n) (c : Slot μ lam n → ℂ) (j : Fin (n+1)) :
    Submodule ℂ (BoxIndex μ lam → ℂ) where
  carrier := {v | ∀ q, ¬ Pivot A j q → v q = ∑ p, v p * entry c j p q}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw q hq
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hv q hq, hw q hq]
  smul_mem' := by
    intro a v hv q hq
    simp only [Pi.smul_apply, smul_eq_mul, hv q hq, mul_sum, mul_assoc]

/-- Multiplication by a monomial step with row and column increments
given by d. Images outside the skew diagram are discarded. -/
def move (d : ℕ × ℕ) (v : BoxIndex μ lam → ℂ) (q : BoxIndex μ lam) : ℂ :=
  ∑ p, if (p : BoxIndex μ lam).val + d = q.val then v p else 0

/-- The chart of the ballot grid `A`. The grid fixes the pivots, hence the
content and the ballot condition. The equations say that the entries outside the
free slots vanish, that the stages are nested, that the right shift preserves
each stage and that the up shift sends each stage into the next. They are
imposed on all complex vectors. -/
def chart (A : Locus μ ν lam n) : Set (Slot μ lam n → ℂ) :=
  {c | (∀ s, ¬ FreeSlot A s → c s = 0) ∧
    (∀ j : Fin n, space A c j.succ ≤ space A c j.castSucc) ∧
    (∀ j v, v ∈ space A c j → move (0,1) v ∈ space A c j) ∧
    (∀ (j : Fin n) v, v ∈ space A c j.castSucc → move (1,0) v ∈ space A c j.succ)}

/-- At the origin of a chart each stage is the span of its pivot basis
vectors. -/
theorem mem_space_zero (A : Locus μ ν lam n) (j : Fin (n+1)) (v : BoxIndex μ lam → ℂ) :
    v ∈ space A 0 j ↔ ∀ q, ¬ Pivot A j q → v q = 0 := by
  change (∀ q, ¬ Pivot A j q → v q = ∑ p, v p * entry 0 j p q) ↔ _
  simp [entry]

/-- At a coordinate flag, interlacing gives the two operator conditions. -/
theorem zero_mem_chart (A : Locus μ ν lam n) : 0 ∈ chart A := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro j v hv
    rw [mem_space_zero] at hv ⊢
    intro q hq
    exact hv q fun h => hq ((A.prop.1.step q.val.1 j).trans h)
  · intro j v hv
    rw [mem_space_zero] at hv ⊢
    intro q hq
    unfold move
    apply sum_eq_zero
    intro p _
    split
    next he =>
      apply hv p
      intro hp
      apply hq
      unfold Pivot
      rw [← he]
      exact hp.trans (Int.ofNat_le.mpr (Nat.le_succ _))
    next => rfl
  · intro j v hv
    rw [mem_space_zero] at hv ⊢
    intro q hq
    unfold move
    apply sum_eq_zero
    intro p _
    split
    next he =>
      apply hv p
      intro hp
      apply hq
      unfold Pivot
      rw [← he]
      exact (A.prop.1.cross p.val.1 j).trans hp
    next => rfl

/-- Scaling the ambient monomial basis transforms the graph entries by
their weight ratios. -/
theorem scale_mem (A : Locus μ ν lam n) (c : Slot μ lam n → ℂ) (j : Fin (n+1))
    (t : Torus) (v : BoxIndex μ lam → ℂ) :
    ComplexEuler.scale wt t v ∈ space A (ComplexEuler.scale ratio t c) j ↔
      v ∈ space A c j := by
  have term (p q : BoxIndex μ lam) :
      ComplexEuler.scale wt t v p * entry (ComplexEuler.scale ratio t c) j p q =
        (wt t q : ℂ) * (v p * entry c j p q) := by
    by_cases h : p = q
    · simp [entry,h]
    · simp [entry,h,ComplexEuler.scale,ratio,div_eq_mul_inv]
      field_simp
  change (∀ q, ¬ Pivot A j q → ComplexEuler.scale wt t v q =
    ∑ p, ComplexEuler.scale wt t v p * entry (ComplexEuler.scale ratio t c) j p q) ↔
    ∀ q, ¬ Pivot A j q → v q = ∑ p, v p * entry c j p q
  simp only [term, ← mul_sum]
  exact forall_congr' fun q => imp_congr_right fun _ => mul_right_inj' (wt t q).ne_zero

/-- Inverse scaling restores every vector. -/
theorem scale_back (t : Torus) (v : BoxIndex μ lam → ℂ) :
    ComplexEuler.scale wt t (ComplexEuler.scale wt t⁻¹ v) = v := by
  funext p
  have hi : wt t⁻¹ p = (wt t p)⁻¹ := by simp [wt,mul_comm]
  simp [ComplexEuler.scale,hi]

/-- Moving by d changes the character by the same unit at every cell. -/
theorem scale_move (d : ℕ × ℕ) (t : Torus) (v : BoxIndex μ lam → ℂ) :
    ComplexEuler.scale wt t (move d v) =
      ((t.1^d.1 * t.2^d.2 : ℂˣ) : ℂ) • move d (ComplexEuler.scale wt t v) := by
  funext q
  simp only [ComplexEuler.scale, move, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro p _
  split
  next he =>
    have heq : wt t q = (t.1^d.1 * t.2^d.2) * wt t p := by
      unfold wt
      rw [← he]
      simp only [Prod.fst_add, Prod.snd_add, pow_add]
      ac_rfl
    rw [heq, Units.val_mul, mul_assoc]
  next => simp

/-- Operator incidence is unchanged by the scalar twist of a monomial. -/
theorem transport_move (t : Torus) (A : Locus μ ν lam n) (c : Slot μ lam n → ℂ)
    (d : ℕ × ℕ) (j k : Fin (n+1))
    (h : ∀ v ∈ space A c j, move d v ∈ space A c k)
    (v : BoxIndex μ lam → ℂ) (hv : v ∈ space A (ComplexEuler.scale ratio t c) j) :
    move d v ∈ space A (ComplexEuler.scale ratio t c) k := by
  let w := ComplexEuler.scale wt t⁻¹ v
  have hw : ComplexEuler.scale wt t w = v := scale_back t v
  have hx := (scale_mem A c k t _).mpr (h w ((scale_mem A c j t w).mp (hw.symm ▸ hv)))
  rw [scale_move, hw] at hx
  exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).mp hx

/-- Every incidence equation holds after scaling, including those at
noncoordinate complex flags. -/
theorem scale_chart (A : Locus μ ν lam n) (t : Torus) {c : Slot μ lam n → ℂ}
    (hc : c ∈ chart A) : ComplexEuler.scale ratio t c ∈ chart A := by
  refine ⟨fun s h => by simp [ComplexEuler.scale,hc.1 s h], ?_,
    fun j => transport_move t A c _ _ _ (hc.2.2.1 j),
    fun j => transport_move t A c _ _ _ (hc.2.2.2 j)⟩
  intro j v hv
  have h := (scale_mem A c j.succ t (ComplexEuler.scale wt t⁻¹ v)).mp
    (by rw [scale_back]; exact hv)
  simpa only [scale_back] using
    (scale_mem A c j.castSucc t _).mpr (hc.2.1 j h)

/-- The chart is torus invariant in both directions. -/
theorem scale_chart_iff (A : Locus μ ν lam n) (t : Torus) (c : Slot μ lam n → ℂ) :
    ComplexEuler.scale ratio t c ∈ chart A ↔ c ∈ chart A := by
  refine ⟨fun hc => ?_, scale_chart A t⟩
  have he : ComplexEuler.scale ratio t⁻¹ (ComplexEuler.scale ratio t c) = c := by
    funext s
    have hi : ratio t⁻¹ s = (ratio t s)⁻¹ := by simp [ratio,wt,div_eq_mul_inv,mul_comm]
    simp [ComplexEuler.scale,hi]
  exact he ▸ scale_chart A t⁻¹ hc

/-- `ComplexEuler.chi order (chart A) = 1` for every list `order` of coordinates.
For a list that contains each coordinate once, such as the list in `chiC`, this
says that the chart has Euler integral one. The proof needs no smoothness
hypothesis and no affine paving. -/
theorem chi_chart (A : Locus μ ν lam n) (order : List (Slot μ lam n)) :
    ComplexEuler.chi order (chart A) = 1 :=
  ComplexEuler.chi_eq_one ratio ratio_onto order _ (zero_mem_chart A) (scale_chart_iff A)

/-- The complex ballot locus, defined as the disjoint union of the charts over
the ballot grids. Section 8 of `notes/skew_flag_lr/reflection.md` proves on paper
that every flag of the ballot locus lies in one of these charts. -/
abbrev FullLocus (μ ν lam : YoungDiagram) (n : ℕ) :=
  Σ A : Locus μ ν lam n, ↥(chart A)

/-- The reduced pivot row has its own basis coordinate and the indicated
off-pivot entries, including arbitrary complex coefficients. -/
def graphRow (c : Slot μ lam n → ℂ) (j : Fin (n+1)) (p q : BoxIndex μ lam) : ℂ :=
  (if p = q then 1 else 0) + entry c j p q

/-- Nonzero entries go from a pivot to a nonpivot. -/
theorem entry_support {A : Locus μ ν lam n} {c : Slot μ lam n → ℂ}
    (hc : ∀ s, ¬ FreeSlot A s → c s = 0) {j : Fin (n+1)} {p q : BoxIndex μ lam}
    (he : entry c j p q ≠ 0) : Pivot A j p ∧ ¬ Pivot A j q := by
  unfold entry at he
  split at he
  next h =>
    have hs : FreeSlot A (j,⟨(p,q),h⟩) := by_contra fun hn => he (hc _ hn)
    exact ⟨hs.1,hs.2.1⟩
  next => contradiction

/-- The pivot rows lie in their stage subspace. -/
theorem graphRow_mem {A : Locus μ ν lam n} {c : Slot μ lam n → ℂ}
    (hc : ∀ s, ¬ FreeSlot A s → c s = 0) {j : Fin (n+1)} {p : BoxIndex μ lam}
    (hp : Pivot A j p) : graphRow c j p ∈ space A c j := by
  intro q hq
  rw [sum_eq_single p]
  · have h : p ≠ q := fun e => hq (e ▸ hp)
    simp [graphRow,h,entry]
  · intro r _ hr
    by_cases h : entry c j r q = 0
    · simp [h]
    · have hz : entry c j p r = 0 := by
        by_contra he
        exact (entry_support hc he).2 (entry_support hc h).1
      simp [graphRow,Ne.symm hr,hz]
  · simp

/-- Every vector of a stage is reconstructed from its pivot coordinates. -/
theorem graphRow_sum {A : Locus μ ν lam n} {c : Slot μ lam n → ℂ}
    (hc : ∀ s, ¬ FreeSlot A s → c s = 0) {j : Fin (n+1)}
    {v : BoxIndex μ lam → ℂ} (hv : v ∈ space A c j) :
    ∑ p ∈ univ.filter (Pivot A j), v p • graphRow c j p = v := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, graphRow,
    mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_filter, mem_univ,
    true_and]
  by_cases hq : Pivot A j q
  · rw [sum_eq_zero (f := fun p => v p * entry c j p q)]
    · simp [hq]
    intro p _
    have hz : entry c j p q = 0 := by
      by_contra h
      exact (entry_support hc h).2 hq
    rw [hz,mul_zero]
  · simp only [hq, ↓reduceIte, zero_add]
    refine Eq.trans ?_ (hv q hq).symm
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hz : entry c j p q = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hp,(entry_support hc h).1⟩)
    rw [hz,mul_zero]

/-- The stage subspaces determine all the entries in a given reduced chart. -/
theorem chart_ext {A : Locus μ ν lam n} {c d : Slot μ lam n → ℂ}
    (hc : c ∈ chart A) (hd : d ∈ chart A) (h : space A c = space A d) : c = d := by
  funext s
  by_cases hs : FreeSlot A s
  · rcases s with ⟨j,⟨⟨p,q⟩,hne⟩⟩
    have hp : Pivot A j p := hs.1
    have hq : ¬ Pivot A j q := hs.2.1
    have hv := graphRow_mem hc.1 hp
    rw [h] at hv
    have he := hv q hq
    rw [sum_eq_single p] at he
    · simpa [graphRow,entry,hne] using he
    · intro r _ hr
      by_cases hz : entry d j r q = 0
      · simp [hz]
      · have ho : entry c j p r = 0 := by
          by_contra hn
          exact (entry_support hc.1 hn).2 (entry_support hd.1 hz).1
        simp [graphRow,Ne.symm hr,ho]
    · simp
  · rw [hc.1 s hs,hd.1 s hs]

/-- A flag is torus-fixed if every row and column scaling preserves
membership in each of its subspaces. -/
def FixedSpaces (A : Locus μ ν lam n) (c : Slot μ lam n → ℂ) : Prop :=
  ∀ (t : Torus) j v, ComplexEuler.scale wt t v ∈ space A c j ↔ v ∈ space A c j

/-- Subspace fixedness agrees with coordinate fixedness by uniqueness
of the reduced rows. -/
theorem fixedSpaces_iff {A : Locus μ ν lam n} {c : Slot μ lam n → ℂ} (hc : c ∈ chart A) :
    FixedSpaces A c ↔ ∀ t, ComplexEuler.scale ratio t c = c := by
  constructor
  · intro h t
    apply chart_ext (scale_chart A t hc) hc
    funext j
    ext v
    simpa only [scale_back] using
      (scale_mem A c j t (ComplexEuler.scale wt t⁻¹ v)).trans (h t⁻¹ j v)
  · intro h t j v
    simpa only [h t] using scale_mem A c j t v

/-- Fixed points under all row and column scalings of the complex flags. -/
abbrev TorusFixed (μ ν lam : YoungDiagram) (n : ℕ) :=
  {x : FullLocus μ ν lam n // FixedSpaces x.1 x.2.val}

/-- Each chart contains one torus-fixed flag, the coordinate flag at its
origin. The ballot grids therefore index the torus-fixed flags. -/
def fixedChartEquiv (μ ν lam : YoungDiagram) (n : ℕ) :
    TorusFixed μ ν lam n ≃ Locus μ ν lam n where
  toFun x := x.val.1
  invFun A := ⟨⟨A,0,zero_mem_chart A⟩, (fixedSpaces_iff (zero_mem_chart A)).mpr (by intro t; ext; simp [ComplexEuler.scale])⟩
  left_inv := by
    rintro ⟨⟨A,c,hc⟩,h⟩
    have he : c = 0 := by
      funext s
      obtain ⟨t,ht⟩ := ratio_onto s (-1)
      have hz : ComplexEuler.scale ratio t c s = c s := congrFun ((fixedSpaces_iff hc).mp h t) s
      simp only [ComplexEuler.scale, ht, Units.val_neg, Units.val_one] at hz
      change c s = (0 : ℂ)
      linear_combination -hz / 2
    subst c
    rfl
  right_inv _ := rfl

/-- The set of flags in a chart that are not torus-fixed has integral zero, for
every list `order` of coordinates. As in `chi_chart`, this is the Euler integral
when the list contains each coordinate once. -/
theorem chi_nonfixed (A : Locus μ ν lam n) (order : List (Slot μ lam n)) :
    ComplexEuler.chi order {c ∈ chart A | ¬ FixedSpaces A c} = 0 := by
  have h0 : FixedSpaces A 0 :=
    (fixedSpaces_iff (zero_mem_chart A)).mpr (by intro t; ext; simp [ComplexEuler.scale])
  have comm (u t : Torus) (c : Slot μ lam n → ℂ) :
      ComplexEuler.scale ratio u (ComplexEuler.scale ratio t c) =
        ComplexEuler.scale ratio t (ComplexEuler.scale ratio u c) := by
    ext s
    exact mul_left_comm _ _ _
  have inj (t : Torus) : Function.Injective
      (ComplexEuler.scale (ratio (μ := μ) (lam := lam) (n := n)) t) := by
    intro x y he
    funext s
    exact mul_left_cancel₀ (ratio t s).ne_zero (congrFun he s)
  have inv (t : Torus) (c : Slot μ lam n → ℂ) :
      (ComplexEuler.scale ratio t c ∈ chart A ∧ ¬ FixedSpaces A (ComplexEuler.scale ratio t c)) ↔
        (c ∈ chart A ∧ ¬ FixedSpaces A c) := by
    rw [scale_chart_iff]
    apply and_congr_right
    intro hc
    rw [fixedSpaces_iff (scale_chart A t hc), fixedSpaces_iff hc]
    exact not_congr (forall_congr' fun u => by rw [comm u t, (inj t).eq_iff])
  unfold ComplexEuler.chi
  simp only [Set.mem_ofPred_eq]
  rw [ComplexEuler.integral_eq_origin ratio ratio_onto _ _ (by
    intro t x
    have hi := inv t x
    split <;> split <;> first | rfl | tauto)]
  simp [h0]

/-- Finite index set for the disjoint chart sum. -/
instance locusFinite : Finite (Locus μ ν lam n) :=
  Finite.of_injective (survivors μ ν lam n).symm (survivors μ ν lam n).symm.injective

/-- The Euler integral of the ballot locus: the sum over the ballot grids of the
integrals of the charts. The list `univ.toList` contains each coordinate once. -/
def chiC (μ ν lam : YoungDiagram) (n : ℕ) : ℤ :=
  ∑ᶠ A : Locus μ ν lam n, ComplexEuler.chi univ.toList (chart A)

/-- The Euler integral of the ballot locus is the number of its torus-fixed
flags. Both sides are indexed by the ballot grids, so the statement says that
each chart has integral one (`chi_chart`). `chiC_eq_compactSupportChi` in
`UnionBallotComparison` compares the integral with compactly supported
cohomology. -/
theorem chiC_eq_card_fixed (μ ν lam : YoungDiagram) (n : ℕ) :
    chiC μ ν lam n = (Nat.card (TorusFixed μ ν lam n) : ℤ) := by
  let := Fintype.ofFinite (Locus μ ν lam n)
  rw [Nat.card_congr (fixedChartEquiv μ ν lam n), Nat.card_eq_fintype_card]
  simp [chiC, finsum_eq_sum_of_fintype, chi_chart]

/-- The Euler integral of the ballot locus is the Littlewood–Richardson
coefficient, when `n` bounds the number of rows of `lam` and `ν`. The proof
combines `chiC_eq_card_fixed` with `lrCoeff_eq_locus`. -/
theorem lrCoeff_eq_chiC (μ ν lam : YoungDiagram) (hl : lam.length ≤ n) (hv : ν.length ≤ n) :
    lrCoeff μ ν lam = (chiC μ ν lam n : ℚ) := by
  rw [chiC_eq_card_fixed, Nat.card_congr (fixedChartEquiv μ ν lam n),
    lrCoeff_eq_locus μ ν lam hl hv]
  simp

end UnionCorr.Horizontal.Ballot
