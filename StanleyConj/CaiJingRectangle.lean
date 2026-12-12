import StanleyConj.Jack613
import StanleyConj.JackStanleyPieriProof
import StanleyConj.KnopTopPart
import StanleyConj.MacSkewDuality
import StanleyConj.PieriInduction

/-!
# Jack pairings with rectangular output

W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14, determine the support and value of the integral pairing for a
rectangle `λ = (r^s)`. The result is
`SymFun.CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`.

The paper expands in products of one-row functions. Here vertical Pieri
gives the dominance bound by induction, and removing the first column gives
a recurrence for the monic pairing. The row factors telescope. Converting to
integral functions splits the upper hooks of the rectangle into the two
products needed for the formula. All cell indices start at zero.
-/

noncomputable section
open YoungDiagram Finset
namespace SymFun.CaiJing
open Jack613Aux

local notation "K" => RatFunc ℚ
variable {P : YoungDiagram → SymFun K} {r s k : ℕ} {μ ν τ σ : YoungDiagram}

/-- The pairing with the rectangular monic Jack function of width `r` and height `s`. -/
private def monicPair (P : YoungDiagram → SymFun K) (r s : ℕ) (μ ν : YoungDiagram) : K :=
  jackForm jackAlpha (P μ * P ν) (P (rect r s))

/-- Multiplication by the elementary function can be applied to either input before
pairing. Expanding both products gives the two vertical Pieri sums. -/
private theorem transfer (hP : IsJackP jackAlpha P) (μ σ : YoungDiagram) (hk : 1 ≤ k) :
    ∑ τ ∈ vStrips σ k, jackVPieriCoeff jackAlpha σ τ * monicPair P r s μ τ =
    ∑ ρ ∈ vStrips μ k, jackVPieriCoeff jackAlpha μ ρ * monicPair P r s ρ σ := by
  have h (a b : YoungDiagram) :
      jackForm jackAlpha (P a * (P b * eFun k)) (P (rect r s)) =
        ∑ t ∈ vStrips b k, jackVPieriCoeff jackAlpha b t * monicPair P r s a t := by
    rw [knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP b k hk, mul_sum]
    simp only [mul_smul_comm, monicPair, jackForm, diagForm_sum_smul_left]
  rw [← h, mul_left_comm, h]
  exact sum_congr rfl fun t _ => by simp only [monicPair, mul_comm (P σ) (P t)]

/-- Containment in the rectangle bounds the number of rows and the first row length. -/
private theorem bounds (h : μ ≤ rect r s) : μ.length ≤ s ∧ μ.rowLen 0 ≤ r := by
  constructor
  · by_contra! hn
    have hm : (s, 0) ∈ μ := mem_iff_lt_colLen.mpr hn
    have ht := mem_iff_lt_rowLen.mp (show (s, 0) ∈ rect r s from h hm)
    simp [rowLen_rect] at ht
  · have ht := rowLen_le h 0
    rw [rowLen_rect] at ht
    split at ht <;> omega

/-- Taking the rotated complement twice recovers any diagram inside the rectangle.
The containment hypothesis gives both bounds required by `complDiagram_complDiagram`. -/
theorem complDiagram_complDiagram_of_le_rect (hμ : μ ≤ rect r s) :
    (μ.complDiagram s r).complDiagram s r = μ :=
  complDiagram_complDiagram (bounds hμ).1 (bounds hμ).2

/-- The empty partition has the full rectangle as its rotated complement. -/
private theorem compl_bot (r s : ℕ) : (⊥ : YoungDiagram).complDiagram s r = rect r s := by
  apply ext_of_rowLen_lt (length_complDiagram_le _ _) (bounds (le_refl (rect r s))).1
  intro i hi
  rw [rowLen_complDiagram hi, MacPieri.rowLen_bot, Nat.sub_zero, rowLen_rect, if_pos hi]

/-- Monicity of the Jack family in degree zero, via the one-column identity. -/
private theorem empty_eq_one (hP : IsJackP jackAlpha P) : P ⊥ = 1 := by
  have he := eq_rect_one_of_rowLen_zero_le_one (μ := ⊥) (by rw [MacPieri.rowLen_bot]; decide)
  rw [he, SchurFacts.length_bot, macdonald1995_vi_sec_10_jack_p_one_column_eq_e hP, eFun_zero]

/-- Rotating the complement in an enclosing rectangle reverses a vertical strip
and preserves its size. -/
private theorem compl_strip (hν : ν ≤ rect r s) (hv : ν ∈ vStrips μ k) :
    μ.complDiagram s r ∈ vStrips (ν.complDiagram s r) k := by
  obtain ⟨hz, hle, hg⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
  obtain ⟨hm, hw⟩ := bounds (hle.trans hν)
  obtain ⟨hn, hb⟩ := bounds hν
  refine (SchurFacts.mem_vStrips_iff _ _ _).mpr ⟨?_, ?_, ?_⟩
  · have := size_complDiagram hm hw
    have := size_complDiagram hn hb
    omega
  · rintro ⟨i, j⟩ hj
    change (i, j) ∈ ν.complDiagram s r at hj
    have hi := (MacCongruence.lt_length_of_mem hj).trans_le (length_complDiagram_le ν r)
    rw [mem_iff_lt_rowLen, rowLen_complDiagram hi] at hj ⊢
    exact hj.trans_le (Nat.sub_le_sub_left (rowLen_le hle _) _)
  · intro i
    by_cases hi : i < s
    · rw [rowLen_complDiagram hi, rowLen_complDiagram hi]
      specialize hg (s - 1 - i)
      omega
    · rw [rowLen_eq_zero_of_length_le ((length_complDiagram_le μ r).trans (le_of_not_gt hi))]
      omega

/-- Among vertical strips from a diagram dominated by `σ`, adding to the first
`k` rows of `σ` gives a dominance bound for every output. -/
private theorem strip_domLE {d : ℕ} (hk : k ≤ d) (hd : σ.size + k = d)
    (h : τ.DomLE σ) (hv : ν ∈ vStrips τ k) :
    ν.DomLE (PairForm.addStrip σ (initSeg d k)) := by
  classical
  have ht : τ.size + k = d := by rw [h.1, hd]
  have hex : ∑ I ∈ MacPieri.strips d k τ,
      (if PairForm.addStrip τ I = ν then 1 else 0 : ℕ) ≠ 0 := by
    rw [← sum_vStrips_by_rows τ k d ht (fun a => if a = ν then 1 else 0)]
    simp [hv]
  obtain ⟨I, hI, he⟩ := exists_ne_zero_of_sum_ne_zero hex
  have eq : PairForm.addStrip τ I = ν := by simpa using he
  rw [← eq]
  apply (MacPieri.addStrip_domLE hk hI).trans
  have hl : τ.length ≤ d := τ.length_le_size.trans (by omega)
  have hs : σ.length ≤ d := σ.length_le_size.trans (by omega)
  have hr (a : YoungDiagram) (ha : a.length ≤ d) (i : ℕ) :
      (PairForm.addStrip a (initSeg d k)).rowLen i =
        a.rowLen i + if i < k then 1 else 0 := by
    by_cases hi : i < d
    · simpa [PairForm.indNat, initSeg] using
        PairForm.rowLen_addStrip (MacPieri.anti_initSeg (n := d) a k) ⟨i, hi⟩
    · rw [rowLen_eq_zero_of_length_le ((PairForm.length_addStrip_le _ _).trans (le_of_not_gt hi)),
        rowLen_eq_zero_of_length_le (ha.trans (le_of_not_gt hi)), if_neg (by omega)]
  constructor
  · rw [MacPieri.size_addStrip hl (MacPieri.anti_initSeg _ _),
      MacPieri.size_addStrip hs (MacPieri.anti_initSeg _ _), h.1]
  · intro n
    simp only [hr τ hl, hr σ hs, sum_add_distrib]
    exact Nat.add_le_add_right (h.2 n) _

/-! ## Support in the rectangle -/

/-- A nonzero monic pairing forces the first input into the rectangle and its
rotated complement below the second input in dominance. The induction uses the
leading term of vertical Pieri and bounds all the other terms by that diagram. -/
private theorem support_bound (hP : IsJackP jackAlpha P) (ν μ : YoungDiagram)
    (hn : monicPair P r s μ ν ≠ 0) : μ ≤ rect r s ∧ (μ.complDiagram s r).DomLE ν := by
  classical
  revert μ
  refine verticalPieri_induction
    (fun a => ∀ b, monicPair P r s b a ≠ 0 →
      b ≤ rect r s ∧ (b.complDiagram s r).DomLE a) ?_ ?_ ν
  · intro b hb
    rw [monicPair, empty_eq_one hP, mul_one] at hb
    have he : b = rect r s := by
      by_contra h
      exact hb (hP.orthogonal _ _ h)
    subst b
    refine ⟨le_rfl, ?_⟩
    have hbot := bounds (show (⊥ : YoungDiagram) ≤ rect r s from bot_le)
    rw [← compl_bot, complDiagram_complDiagram hbot.1 hbot.2]
    exact ⟨rfl, fun _ => le_rfl⟩
  intro a k d hk hkd _ hd ha hother b hb
  let I₀ := initSeg d k
  have h₀ : I₀ ∈ MacPieri.strips d k a :=
    MacPieri.mem_strips.mpr ⟨card_initSeg hkd, MacPieri.anti_initSeg a k⟩
  by_cases hx : ∃ I ∈ (MacPieri.strips d k a).erase I₀,
      monicPair P r s b (PairForm.addStrip a I) ≠ 0
  · obtain ⟨I, hI, hi⟩ := hx
    obtain ⟨hle, hdom⟩ := hother I hI b hi
    exact ⟨hle, hdom.trans (MacPieri.addStrip_domLE hkd (mem_of_mem_erase hI))⟩
  push Not at hx
  have he := transfer (r := r) (s := s) hP b a hk
  rw [sum_vStrips_by_rows a k d hd, ← add_sum_erase _ _ h₀,
    sum_eq_zero (fun I hI => by rw [hx I hI, mul_zero]), add_zero] at he
  have hc : jackVPieriCoeff jackAlpha a (PairForm.addStrip a I₀) ≠ 0 :=
    prod_ne_zero_iff.mpr fun c _ =>
      div_ne_zero (JackLimit.jackBox_ne_zero _ c) (JackLimit.jackBox_ne_zero _ c)
  obtain ⟨ρ, hρ, hp⟩ := exists_ne_zero_of_sum_ne_zero (he ▸ mul_ne_zero hc hb :
    ∑ t ∈ vStrips b k, jackVPieriCoeff jackAlpha b t * monicPair P r s t a ≠ 0)
  obtain ⟨hle, hdom⟩ := ha ρ (right_ne_zero_of_mul hp)
  exact ⟨((SchurFacts.mem_vStrips_iff _ _ _).mp hρ).2.1.trans hle,
    strip_domLE hkd hd hdom (compl_strip hle hρ)⟩

/-- Applying the dominance bound in both orders forces equality with the
rotated complement, since this complement preserves dominance at fixed size. -/
private theorem support (hP : IsJackP jackAlpha P) (hn : monicPair P r s μ ν ≠ 0) :
    ν ≤ rect r s ∧ μ = ν.complDiagram s r := by
  obtain ⟨hm, hm'⟩ := support_bound hP ν μ hn
  rw [monicPair, mul_comm] at hn
  obtain ⟨hv, hv'⟩ := support_bound (r := r) (s := s) hP μ ν hn
  obtain ⟨hl, hw⟩ := bounds hv
  have hd := domLE_complDiagram (length_complDiagram_le μ r) hl
    (rowLen_complDiagram_le μ r 0) hw hm'
  rw [complDiagram_complDiagram_of_le_rect hm] at hd
  refine ⟨hv, ?_⟩
  by_contra h
  exact Nat.lt_asymm (domMeasure_lt hd h) (domMeasure_lt hv' (Ne.symm h))

/-! ## The first-column recurrence -/

/-- Deleting the first column gives a vertical strip in which every nonempty
row grows. Empty rows of the smaller diagram are allowed in the strip. -/
private theorem first_column (ν : YoungDiagram) :
    ∃ σ, σ.length ≤ ν.length ∧ (∀ i < ν.length, ν.rowLen i = σ.rowLen i + 1) ∧
      ν ∈ vStrips σ ν.length := by
  let f (i : Fin ν.length) := ν.rowLen i - 1
  have hf : Antitone f := fun i j hij => Nat.sub_le_sub_right (ν.rowLen_anti _ _ hij) 1
  let σ := ofAntitone f hf
  have hl : σ.length ≤ ν.length := length_ofAntitone_le f hf
  have hr (i : ℕ) (hi : i < ν.length) : ν.rowLen i = σ.rowLen i + 1 := by
    have he : σ.rowLen i = ν.rowLen i - 1 := rowLen_ofAntitone f hf ⟨i, hi⟩
    have hp : 0 < ν.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
    omega
  refine ⟨σ, hl, hr, (SchurFacts.mem_vStrips_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [ν.size_eq_sum_range (n := ν.length) le_rfl, σ.size_eq_sum_range hl,
      sum_congr rfl (fun i hi => hr i (mem_range.mp hi)), sum_add_distrib]
    simp
  · rintro ⟨i, j⟩ hj
    change (i, j) ∈ σ at hj
    have hi := (MacCongruence.lt_length_of_mem hj).trans_le hl
    rw [mem_iff_lt_rowLen, hr i hi]
    exact Nat.lt_succ_of_lt (mem_iff_lt_rowLen.mp hj)
  · intro i
    by_cases hi : i < ν.length
    · exact (hr i hi).le
    · rw [rowLen_eq_zero_of_length_le (le_of_not_gt hi)]
      omega

/-- In the row form of vertical Pieri, each growing row interacts only with
unchanged rows above it. The product may be padded by empty rows. -/
private theorem pieri_product {d : ℕ} (hv : ν ∈ vStrips σ k) (hd : ν.length ≤ d) :
    jackVPieriCoeff jackAlpha σ ν =
      ∏ j ∈ range d, ∏ i ∈ (range j).filter
        (fun i => ν.rowLen i = σ.rowLen i ∧ ν.rowLen j = σ.rowLen j + 1), fac σ ν i j := by
  obtain ⟨_, hle, hg⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
  rw [← jackVPieriCoeff613_eq hle hg]
  refine prod_subset (range_mono hd) ?_
  intro j _ hj
  have hz := rowLen_eq_zero_of_length_le (le_of_not_gt (mt mem_range.mpr hj))
  simp [hz]

/-- If every row of the output grows, the vertical Pieri coefficient is one. -/
private theorem pieri_full (hv : ν ∈ vStrips σ ν.length)
    (hr : ∀ i < ν.length, ν.rowLen i = σ.rowLen i + 1) :
    jackVPieriCoeff jackAlpha σ ν = 1 := by
  rw [pieri_product hv le_rfl]
  refine prod_eq_one fun j hj => prod_eq_one fun i hi => ?_
  obtain ⟨hij, he, _⟩ := mem_filter.mp hi
  rw [hr i ((mem_range.mp hij).trans (mem_range.mp hj))] at he
  omega

/-- For complementary inputs the two Pieri sums each have a single possible
nonzero term. Removing the first column of `ν` therefore multiplies the smaller
pairing by the Pieri coefficient on the complementary side. -/
private theorem pairing_step (hP : IsJackP jackAlpha P) (hν : ν ≤ rect r s)
    (hk : 1 ≤ ν.length) (hv : ν ∈ vStrips σ ν.length)
    (hr : ∀ i < ν.length, ν.rowLen i = σ.rowLen i + 1) :
    monicPair P r s (ν.complDiagram s r) ν =
      jackVPieriCoeff jackAlpha (ν.complDiagram s r) (σ.complDiagram s r) *
        monicPair P r s (σ.complDiagram s r) σ := by
  classical
  have he := transfer (r := r) (s := s) hP (ν.complDiagram s r) σ hk
  rw [sum_eq_single_of_mem ν hv, pieri_full hv hr, one_mul,
    sum_eq_single_of_mem _ (compl_strip hν hv)] at he
  · exact he
  · intro ρ _ hρ
    exact mul_eq_zero_of_right _ (by
      by_contra hn
      exact hρ (support hP hn).2)
  · intro τ _ hτ
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨ht, hc⟩ := support hP hn
    exact hτ (complDiagram_inj (bounds ht).1 (bounds hν).1 (bounds ht).2 (bounds hν).2 hc.symm)

/-- The quotient of hook ratios contributed by a row of arm length `a`.
The two leg lengths are measured in the first column and in the rectangle. -/
private def rowFactor (a p q : ℕ) : K := hU a p / hL a p * (hL a q / hU a q)

/-- In a growing row of the complement the unchanged rows contribute consecutive
factors. Telescoping leaves only the two endpoint hook ratios. -/
private theorem row_product {i : ℕ} (hi : i < k) (hk : k ≤ s) (a : ℕ) :
    ∏ p ∈ range (s - k), tf a (s - 1 - i - p - 1) =
      rowFactor a (k - i - 1) (s - i - 1) := by
  calc
    _ = ∏ e ∈ Ico (k - i - 1) (s - i - 1), tf a e := by
      rw [prod_Ico_eq_prod_range, show s - i - 1 - (k - i - 1) = s - k by omega]
      conv_rhs => rw [← prod_range_reflect]
      exact prod_congr rfl fun p hp => by
        have := mem_range.mp hp
        congr 1
        omega
    _ = _ := by
      rw [prod_Ico_tf _ _ _ (by omega), rowFactor]
      simp only [div_eq_mul_inv]
      ring

/-- When a first column is removed, exactly the last `ν.length` rows of the
complement grow. Every earlier row is a full row of width `r`. The row form of
vertical Pieri then gives a product of endpoint ratios indexed by the rows of `ν`. -/
private theorem compl_pieri (hν : ν ≤ rect r s) (hl : σ.length ≤ ν.length)
    (hv : ν ∈ vStrips σ ν.length) (hr : ∀ i < ν.length, ν.rowLen i = σ.rowLen i + 1) :
    jackVPieriCoeff jackAlpha (ν.complDiagram s r) (σ.complDiagram s r) =
      ∏ i ∈ range ν.length, rowFactor (σ.rowLen i) (ν.length - i - 1) (s - i - 1) := by
  let a := ν.complDiagram s r
  let b := σ.complDiagram s r
  obtain ⟨hk, hw⟩ := bounds hν
  have full (p : ℕ) (hp : p < s - ν.length) : a.rowLen p = r ∧ b.rowLen p = r := by
    have ht : ν.length ≤ s - 1 - p := by omega
    simp only [a, b, rowLen_complDiagram (show p < s by omega),
      rowLen_eq_zero_of_length_le ht, rowLen_eq_zero_of_length_le (hl.trans ht), Nat.sub_zero,
      and_self]
  have grow (p : ℕ) (hp : p < s) (hb : s - ν.length ≤ p) :
      b.rowLen p = a.rowLen p + 1 := by
    have he := hr (s - 1 - p) (by omega)
    have := rowLen_le_of_rowLen_zero_le hw (s - 1 - p)
    simp only [a, b, rowLen_complDiagram hp]
    omega
  rw [pieri_product (compl_strip hν hv) (length_complDiagram_le σ r), ← prod_range_reflect]
  refine Eq.trans (prod_subset (range_mono hk) ?_).symm ?_
  · intro i hi hni
    have hi' := mem_range.mp hi
    have hi'' := mt mem_range.mpr hni
    obtain ⟨h₁, h₂⟩ := full (s - 1 - i) (by omega)
    change (∏ p ∈ (range (s - 1 - i)).filter
      (fun p => b.rowLen p = a.rowLen p ∧ b.rowLen (s - 1 - i) = a.rowLen (s - 1 - i) + 1),
      fac a b p (s - 1 - i)) = 1
    simp [h₁, h₂]
  · refine prod_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    let j := s - 1 - i
    have hj : j < s := by dsimp [j]; omega
    have hgj : s - ν.length ≤ j := by dsimp [j]; omega
    have hg := grow j hj hgj
    have hf : (range j).filter
        (fun p => b.rowLen p = a.rowLen p ∧ b.rowLen j = a.rowLen j + 1) =
        range (s - ν.length) := by
      ext p
      rw [mem_filter, mem_range, mem_range]
      constructor
      · rintro ⟨hp, he, _⟩
        by_contra! h
        have := grow p (hp.trans hj) h
        omega
      · intro hp
        exact ⟨hp.trans_le hgj, (full p hp).2.trans (full p hp).1.symm, hg⟩
    change (∏ p ∈ (range j).filter
      (fun p => b.rowLen p = a.rowLen p ∧ b.rowLen j = a.rowLen j + 1), fac a b p j) = _
    rw [hf, ← row_product hi' hk]
    refine prod_congr rfl ?_
    intro p hp
    have ⟨h₁, h₂⟩ := full p (mem_range.mp hp)
    have ha : a.rowLen j = r - ν.rowLen i := by
      rw [show a = ν.complDiagram s r from rfl, rowLen_complDiagram hj,
        show s - 1 - j = i by dsimp [j]; omega]
    have hw' := rowLen_le_of_rowLen_zero_le hw i
    have he := hr i hi'
    exact fac_eq ((mem_range.mp hp).trans_le hgj) (by omega) (h₂.trans h₁.symm) rfl hg

/-! ## The monic pairing -/

/-- A product over cells split by rows, with empty products in any extra rows. -/
private theorem prod_rows (h : ν.length ≤ s) (f : ℕ × ℕ → K) :
    ∏ c ∈ ν.cells, f c = ∏ i ∈ range s, ∏ j ∈ range (ν.rowLen i), f (i, j) := by
  rw [KnopTopPart.prod_cells]
  refine prod_subset (range_mono h) ?_
  intro i _ hi
  simp [rowLen_eq_zero_of_length_le (le_of_not_gt (mt mem_range.mpr hi))]

/-- The monic coefficient relative to the squared norm of the rectangle.
Each cell contributes its upper to lower hook ratio and a second ratio
depending only on its coordinates and the height of the rectangle. -/
private def weight (s : ℕ) (ν : YoungDiagram) : K :=
  ∏ c ∈ ν.cells, jackUpper jackAlpha ν c / jackLower jackAlpha ν c *
    (hL c.2 (s - c.1 - 1) / hU c.2 (s - c.1 - 1))

/-- With the first column removed, each remaining column shifts one place left. -/
private theorem shift_col (hl : σ.length ≤ ν.length)
    (hr : ∀ i < ν.length, ν.rowLen i = σ.rowLen i + 1) (j : ℕ) :
    ν.colLen (j + 1) = σ.colLen j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  by_cases hi : i < ν.length
  · rw [hr i hi]
    omega
  · rw [rowLen_eq_zero_of_length_le (le_of_not_gt hi),
      rowLen_eq_zero_of_length_le (hl.trans (le_of_not_gt hi))]
    omega

/-- The first column contributes the ordinary hook ratios at its cells.
In each row the coordinate factors gain their last term. Together these are
the endpoint ratios computed by complementary Pieri. -/
private theorem weight_step (s : ℕ) (hl : σ.length ≤ ν.length)
    (hr : ∀ i < ν.length, ν.rowLen i = σ.rowLen i + 1) :
    weight s ν =
      (∏ i ∈ range ν.length, rowFactor (σ.rowLen i) (ν.length - i - 1) (s - i - 1)) *
        weight s σ := by
  rw [weight, weight, prod_rows (le_refl ν.length), prod_rows hl, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i hi
  have he := hr i (mem_range.mp hi)
  rw [prod_mul_distrib, prod_mul_distrib, he, prod_range_succ', prod_range_succ
    (fun j => hL (i, j).2 (s - (i, j).1 - 1) / hU (i, j).2 (s - (i, j).1 - 1))]
  have hu (j : ℕ) : jackUpper jackAlpha ν (i, j + 1) / jackLower jackAlpha ν (i, j + 1) =
      jackUpper jackAlpha σ (i, j) / jackLower jackAlpha σ (i, j) := by
    simp only [jackUpper, jackLower, arm, leg, shift_col hl hr, he, Nat.add_sub_add_right]
  have hz : jackUpper jackAlpha ν (i, 0) / jackLower jackAlpha ν (i, 0) =
      hU (σ.rowLen i) (ν.length - i - 1) / hL (σ.rowLen i) (ν.length - i - 1) := by
    simp only [jackUpper, jackLower, arm, leg, he, Nat.sub_zero, Nat.add_sub_cancel, hU, hL]
    rfl
  simp only [hu, hz, rowFactor]
  ring

/-- For complementary inputs the monic pairing is the rectangular norm times
the cell product. Induction on the second input removes its first column. -/
private theorem monic_formula (hP : IsJackP jackAlpha P) (ν : YoungDiagram) (hν : ν ≤ rect r s) :
    monicPair P r s (ν.complDiagram s r) ν =
      weight s ν * (jackCU jackAlpha (rect r s) / jackC jackAlpha (rect r s)) := by
  by_cases hk : ν.length = 0
  · have he : ν = ⊥ := ext_of_rowLen_lt hk.le SchurFacts.length_bot.le
      (fun i hi => by omega)
    subst ν
    have hw : weight s ⊥ = 1 := by
      rw [weight, KnopTopPart.prod_cells, SchurFacts.length_bot]
      simp
    rw [hw, one_mul, monicPair, compl_bot, empty_eq_one hP, mul_one, jackForm_P_self hP]
  obtain ⟨σ, hl, hr, hv⟩ := first_column ν
  obtain ⟨hz, hle, _⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
  rw [pairing_step hP hν (by omega) hv hr, compl_pieri hν hl hv hr,
    monic_formula hP σ (hle.trans hν), weight_step s hl hr, mul_assoc]
termination_by ν.size
decreasing_by omega

/-! ## The integral pairing -/

/-- Cai–Jing's `h₁^λ(μ)` for a rectangle of width `r`. For each zero-based
cell `(i,j)` of `μ` with `j < r`, the factor is the leg in `μ` plus `(r - j) α`.

W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7, p. 13. -/
def h₁ (r : ℕ) (μ : YoungDiagram) : K :=
  ∏ c ∈ μ.cells, hU (r - 1 - c.2) (μ.leg c)

/-- Cai–Jing's `h₂^λ(ν)` for a rectangle of height `s`. For each zero-based
cell `(i,j)` of `ν` with `i < s`, the factor is `s - i + j α`.

W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7, p. 13. -/
def h₂ (s : ℕ) (ν : YoungDiagram) : K :=
  ∏ c ∈ ν.cells, hL c.2 (s - c.1 - 1)

/-- The upper hooks of the rectangle in the positions occupied by `ν` after
reversing the columns. This is the denominator of the coordinate factors. -/
private def upperPart (s : ℕ) (ν : YoungDiagram) : K :=
  ∏ c ∈ ν.cells, hU c.2 (s - c.1 - 1)

/-- Within each column the leg lengths in `μ` run through its row indices
in reverse order. The arm parameter in `h₁` is constant on that column. -/
theorem h₁_by_index (r : ℕ) (μ : YoungDiagram) :
    h₁ r μ = ∏ c ∈ μ.cells, hU (r - 1 - c.2) c.1 := by
  have ht (f : ℕ × ℕ → K) : ∏ c ∈ μ.cells, f c =
      ∏ j ∈ range μ.transpose.length, ∏ i ∈ range (μ.colLen j), f (i, j) := by
    have h := MacCongruence.prod_cells_transpose μ (fun c => f c.swap)
    rw [KnopTopPart.prod_cells] at h
    simpa only [Prod.swap_swap, Prod.swap_prod_mk, rowLen_transpose] using h.symm
  rw [h₁, ht, ht (fun c => hU (r - 1 - c.2) c.1)]
  refine prod_congr rfl fun j _ => ?_
  simp only [leg, Nat.sub_right_comm (μ.colLen j) _ 1]
  exact prod_range_reflect (hU (r - 1 - j)) (μ.colLen j)

/-- Reversing the columns in each row lists all upper hooks of the rectangle
in order of increasing arm length. -/
private theorem rect_upper (r s : ℕ) :
    jackCU jackAlpha (rect r s) =
      ∏ i ∈ range s, ∏ j ∈ range r, hU j (s - i - 1) := by
  rw [jackCU, prod_rows (bounds (le_refl (rect r s))).1]
  refine prod_congr rfl fun i hi => ?_
  have hr := mem_range.mp hi
  rw [rowLen_rect, if_pos hr]
  conv_rhs => rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have hc : (rect r s).colLen j = s := by
    rw [← rowLen_transpose, PairForm.transpose_rect, rowLen_rect, if_pos (mem_range.mp hj)]
  simp only [jackUpper, arm, leg, hc, rowLen_rect, if_pos hr, hU,
    Nat.sub_right_comm r j 1]

/-- Split the upper-hook product row by row at `ν.rowLen i`. The remaining
cells, read in reverse row and column order, give `h₁` of the complement. -/
private theorem upper_split (hν : ν ≤ rect r s) :
    jackCU jackAlpha (rect r s) = upperPart s ν * h₁ r (ν.complDiagram s r) := by
  obtain ⟨hl, hw⟩ := bounds hν
  rw [rect_upper, upperPart, prod_rows hl, h₁_by_index,
    prod_rows (length_complDiagram_le ν r)]
  conv_rhs => rhs; rw [← prod_range_reflect]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hle := rowLen_le_of_rowLen_zero_le hw i
  rw [rowLen_complDiagram (show s - 1 - i < s by omega), show s - 1 - (s - 1 - i) = i by omega]
  have he := prod_range_add (fun j => hU j (s - i - 1)) (ν.rowLen i) (r - ν.rowLen i)
  rw [Nat.add_sub_of_le hle] at he
  rw [he]
  congr 1
  conv_rhs => rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  change hU (ν.rowLen i + j) (s - i - 1) =
    hU (r - 1 - (r - ν.rowLen i - 1 - j)) (s - 1 - i)
  congr 1 <;> omega

/-- Separating the two kinds of factors expresses the cell product as the
monic norm times the quotient of two products over the same positions. -/
private theorem weight_eq (s : ℕ) (ν : YoungDiagram) :
    weight s ν = jackCU jackAlpha ν / jackC jackAlpha ν * (h₂ s ν / upperPart s ν) := by
  rw [weight, prod_mul_distrib, prod_div_distrib, prod_div_distrib]
  rfl

/-- Passing from monic functions to integral Jack functions multiplies the
pairing by the three lower-hook products. -/
private theorem integral_eq_monic (P : YoungDiagram → SymFun K) (r s : ℕ) (μ ν : YoungDiagram) :
    jackPair jackAlpha P μ ν (rect r s) =
      jackC jackAlpha μ * jackC jackAlpha ν * jackC jackAlpha (rect r s) *
        monicPair P r s μ ν := by
  simp only [jackPair, jackJ, monicPair, jackForm]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, diagForm_smul_right,
    diagForm_comm, diagForm_smul_right, diagForm_comm]
  ring

/-- For `ν` contained in the rectangle of width `r` and height `s`, the pairing
of its rotated complement with `ν` is the four-factor product of W. Cai and
N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14. The denominator of the monic norm cancels the lower hooks of the
output. Its numerator supplies the upper hooks of the rectangle. -/
theorem jackPair_compl_rect (hP : IsJackP jackAlpha P) (hν : ν ≤ rect r s) :
    jackPair jackAlpha P (ν.complDiagram s r) ν (rect r s) =
      jackC jackAlpha (ν.complDiagram s r) * jackCU jackAlpha ν *
        h₁ r (ν.complDiagram s r) * h₂ s ν := by
  have hu : upperPart s ν ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hU_ne_zero _ _
  rw [integral_eq_monic, monic_formula hP ν hν, weight_eq, upper_split hν]
  field_simp [jackC_alpha_ne_zero, hu]

/-- W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14. For any monic Jack family over `ℚ(α)`, the integral pairing
`⟨J_μ J_ν, J_(r^s)⟩` is nonzero exactly when `ν` lies in the rectangle and
`μ` is its rotated complement. In this case it is
the lower-hook product of `μ` times the upper-hook product of `ν` times the
two rectangular products `h₁` and `h₂`.

The proof uses vertical Pieri in place of the paper's horizontal Pieri expansion.
There is no size hypothesis. Empty inputs and rectangles of zero width or height
are included. -/
theorem cai_jing_1108_2007v2_thm_4_7_rectangular_pairing (hP : IsJackP jackAlpha P)
    (r s : ℕ) (μ ν : YoungDiagram) :
    (jackPair jackAlpha P μ ν (rect r s) ≠ 0 ↔ ν ≤ rect r s ∧ μ = ν.complDiagram s r) ∧
    (ν ≤ rect r s → μ = ν.complDiagram s r →
      jackPair jackAlpha P μ ν (rect r s) =
        jackC jackAlpha μ * jackCU jackAlpha ν * h₁ r μ * h₂ s ν) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [integral_eq_monic]
    exact fun h => support hP (right_ne_zero_of_mul h)
  · rintro ⟨hν, rfl⟩
    rw [jackPair_compl_rect hP hν]
    have hu : jackCU jackAlpha ν ≠ 0 :=
      prod_ne_zero_iff.mpr fun c _ => jackUpper_alpha_ne_zero ν c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (jackC_alpha_ne_zero _) hu)
      (prod_ne_zero_iff.mpr fun _ _ => hU_ne_zero _ _))
      (prod_ne_zero_iff.mpr fun _ _ => hL_ne_zero _ _)
  · rintro hν rfl
    exact jackPair_compl_rect hP hν

end SymFun.CaiJing
