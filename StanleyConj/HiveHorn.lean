import StanleyConj.HiveFeasibility
import StanleyConj.HiveHornIndex

/-!
# Rational Horn sufficiency and the positive Littlewood–Richardson criterion

In the puzzle identity the inputs are the bottom and left increments,
and the output is the diagonal increment. The identity applied to two
linear functions shows that the three selected subsets have the same
size. A negative defect therefore violates one of the proper subset
tests whenever the trace is correct.
-/

noncomputable section
open TriGrid Finset
open scoped Classical
namespace Hive

variable {n : ℕ} {g h : Vtx → ℚ} {l m v : ℕ → ℚ}

/-- Replacing interior heights preserves a prescribed boundary. -/
theorem HasBoundary.congr_exterior (hb : HasBoundary n l m v g)
    (he : ∀ p, p ∉ TriGrid.Inner n → h p = g p) : HasBoundary n l m v h where
  left i hi := (he _ (by simp [TriGrid.Inner])).trans (hb.left i hi)
  diag i hi := (he _ (by simp [TriGrid.Inner])).trans (hb.diag i hi)
  bottom i hi := (he _ (by simp [TriGrid.Inner])).trans (hb.bottom i hi)
  off_tri p hp := (he p (fun a => hp ⟨a.1.le,a.2.1.le,a.2.2.le⟩)).trans (hb.off_tri p hp)

/-- Trace agreement suffices to prescribe the three sides of a height
function before imposing any rhombus inequalities. -/
theorem exists_boundary (hs : ∑ i ∈ range n, l i = (∑ i ∈ range n, v i) + ∑ i ∈ range n, m i) :
    ∃ g, HasBoundary n l m v g := by
  let g (p : Vtx) : ℚ := if p ∈ Tri n then
      if p.2 = n then (∑ i ∈ range n, v i) + ∑ i ∈ range p.1.toNat, m i
      else if p.1 = 0 then ∑ i ∈ range p.2.toNat, v i
      else ∑ i ∈ range p.2.toNat, l i
    else 0
  refine ⟨g,?_⟩
  constructor
  · intro i hi
    by_cases e : i = n
    · subst i; simp [g,Tri]
    · simp [g,Tri,hi,e]
  · intro i hi
    by_cases e : i = n
    · subst i; simp [g,Tri,hs]
    · by_cases hi0 : i = 0
      · subst i; simp [g,Tri,show (0 : ℤ) ≠ n by omega]
      · simp [g,Tri,hi,e,hi0]
  · intro i hi
    simp [g,Tri,hi]
  · intro p hp
    simp [g,hp]

/-- Successive differences of a prefix sum are the prescribed entries. -/
private theorem strict_side {a : ℕ → ℚ} {s : ℤ → ℚ} {b : ℚ}
    (hs : ∀ i : ℕ, i ≤ n → s i = b + ∑ j ∈ range i, a j)
    (ha : ∀ i, a (i+1) < a i) (i : ℤ) (hi : 0 < i) (hin : i < n) :
    s (i+1) - s i < s i - s (i-1) := by
  let j := (i-1).toNat
  have e : (j : ℤ) = i-1 := by unfold j; omega
  rw [← e,show i+1 = ((j+1+1 : ℕ) : ℤ) by omega, show i = ((j+1 : ℕ) : ℤ) by omega,
    hs _ (by omega),hs _ (by omega),hs _ (by omega),sum_range_succ,sum_range_succ]
  linarith [ha j]

/-- Strictly decreasing boundary sequences give a regular boundary. -/
theorem HasBoundary.regular (hb : HasBoundary n l m v g)
    (hl : ∀ i, l (i+1) < l i) (hm : ∀ i, m (i+1) < m i) (hv : ∀ i, v (i+1) < v i) :
    IsRegularBdry n g := by
  exact ⟨strict_side (s := fun i => g (0,i)) (b := 0)
      (fun i hi => by simpa using hb.left i hi) hv,
    strict_side (s := fun i => g (i,n)) (b := ∑ j ∈ range n, v j) (hb.bottom) hm,
    strict_side (s := fun i => g (i,i)) (b := 0)
      (fun i hi => by simpa using hb.diag i hi) hl⟩

/-- Adding a positive quadratic hive regularizes any dominant boundary.
The original extension need not satisfy any rhombus inequalities. -/
theorem HasBoundary.regular_shift (hb : HasBoundary n l m v g)
    (hl : Antitone l) (hm : Antitone m) (hv : Antitone v) (t : ℚ) (ht : 0 < t) :
    IsRegularBdry n (g + t • quadHive n) := by
  apply (hb.add ((hasBoundary_quadHive n).smul t)).regular
  · intro i
    simp [quadLam]
    linarith [hl (Nat.le_succ i)]
  · intro i
    simp [quadMu]
    linarith [hm (Nat.le_succ i)]
  · intro i
    simp [quadNu]
    linarith [hv (Nat.le_succ i)]

/-- Applying the slack identity to a linear function tests the three
boundary cardinalities with arbitrary rational coefficients. -/
private theorem puzzle_linear {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n) (a b : ℚ) :
    (I.card : ℚ) * a + (J.card : ℚ) * b - (K.card : ℚ) * (a + b) = 0 := by
  let g (p : Vtx) : ℚ := if p ∈ Tri n then 0 + a * (p.1 : ℚ) + b * (p.2 : ℚ) else 0
  have hb : HasBoundary n (fun _ => a+b) (fun _ => a) (fun _ => b) g := by
    constructor
    · intro i hi; simp [g,Tri,hi,mul_comm]
    · intro i hi; simp [g,Tri,hi]; ring
    · intro i hi; simp [g,Tri,hi]; ring
    · intro p hp; simp [g,hp]
  have hz (x : Vtx × Fin 3) (hx : x ∈ P.rhombi) : slack g x.1 (dirZMod x.2) = 0 := by
    have hr := P.rhombIn_of_ten (P.mem_rhombi.mp hx)
    simpa only [slack,g,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,ite_true] using
      slack_affine 0 a b x.1 (dirZMod x.2)
  have he := (puzzle_horn_slack_eq hI hJ hK P hb).trans (sum_eq_zero hz)
  simpa [mul_add] using he

/-- The three boundary subsets of a puzzle have the same cardinality
when all their indices lie in the given rank. -/
theorem Puzzle.card_eq {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n) :
    I.card = K.card ∧ J.card = K.card := by
  have a := puzzle_linear P hI hJ hK 1 0
  have b := puzzle_linear P hI hJ hK 0 1
  simp [sub_eq_zero] at a b
  exact ⟨a,b⟩

/-- Rational Horn sufficiency for weakly decreasing rational sequences
of matching trace. Only positive proper subset sizes are tested. -/
theorem exists_hive_of_horn (hl : Antitone l) (hm : Antitone m) (hv : Antitone v)
    (hs : ∑ i ∈ range n, l i = (∑ i ∈ range n, v i) + ∑ i ∈ range n, m i)
    (horn : ∀ (k : ℕ), 0 < k → k < n → ∀ I J K : Finset ℕ,
      I ⊆ range n → J ⊆ range n → K ⊆ range n →
      I.card = k → J.card = k → K.card = k →
      0 < lrCoeff (hornPart I) (hornPart J) (hornPart K) →
      ∑ r ∈ K, l r ≤ (∑ r ∈ I, m r) + ∑ r ∈ J, v r) :
    ∃ h, IsHive n h ∧ HasBoundary n l m v h := by
  obtain ⟨g,hb⟩ := exists_boundary hs
  by_cases ha : Grid.Admits n g
  · obtain ⟨h,hh,he⟩ := ha
    exact ⟨h,hh,hb.congr_exterior he⟩
  obtain ⟨I,J,K,hI,hJ,hK,P,h,he,hneg⟩ :=
    Grid.violating_puzzle ha (hb.regular_shift hl hm hv)
  rw [← puzzle_horn_slack_eq hI hJ hK P (hb.congr_exterior he)] at hneg
  obtain ⟨ci,cj⟩ := P.card_eq hI hJ hK
  have hk : 0 < K.card := by
    by_contra! h0
    have h1 := card_eq_zero.mp (show I.card = 0 by omega)
    have h2 := card_eq_zero.mp (show J.card = 0 by omega)
    have h3 := card_eq_zero.mp (show K.card = 0 by omega)
    simp [h1,h2,h3] at hneg
  have hkn : K.card < n := by
    by_contra! h0
    have h1 := eq_of_subset_of_card_le hI (by rw [card_range]; omega)
    have h2 := eq_of_subset_of_card_le hJ (by rw [card_range]; omega)
    have h3 := eq_of_subset_of_card_le hK (by rw [card_range]; omega)
    rw [h1,h2,h3,hs] at hneg
    linarith
  have hp := (lrCoeff_hornPart_pos_iff_nonempty_puzzle hI hJ hK ci cj rfl).mpr ⟨P⟩
  exact False.elim (hneg.not_ge (sub_nonneg.mpr (horn _ hk hkn I J K hI hJ hK ci cj rfl hp)))

/-- The proper Horn inequalities for partitions give a rational hive.
The trace uses all rows, with zeros appended up to the common rank. -/
theorem nonempty_ratHive_of_horn {μ ν lam : YoungDiagram}
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n)
    (hs : lam.size = μ.size + ν.size)
    (horn : ∀ (k : ℕ), 0 < k → k < n → ∀ I J K : Finset ℕ,
      I ⊆ range n → J ⊆ range n → K ⊆ range n →
      I.card = k → J.card = k → K.card = k →
      0 < lrCoeff (hornPart I) (hornPart J) (hornPart K) →
      ∑ r ∈ K, lam.rowLen r ≤ (∑ r ∈ I, μ.rowLen r) + ∑ r ∈ J, ν.rowLen r) :
    Nonempty (RatHive n μ ν lam) := by
  have hanti (D : YoungDiagram) : Antitone fun i => (D.rowLen i : ℚ) :=
    fun i j hij => Nat.cast_le.mpr (D.rowLen_anti i j hij)
  have ht : ∑ i ∈ range n, lam.rowLen i =
      (∑ i ∈ range n, ν.rowLen i) + ∑ i ∈ range n, μ.rowLen i := by
    rw [YoungDiagram.sum_range_rowLen_of_length_le hl,YoungDiagram.sum_range_rowLen_of_length_le hv,
      YoungDiagram.sum_range_rowLen_of_length_le hm, hs, add_comm]
  obtain ⟨h,hh,hb⟩ := exists_hive_of_horn (n := n) (hanti lam) (hanti μ) (hanti ν)
    (by exact_mod_cast ht) (fun k hk hk' I J K hI hJ hK ci cj ck hp =>
      by exact_mod_cast horn k hk hk' I J K hI hJ hK ci cj ck hp)
  exact ⟨h,hh,hb⟩

end Hive
