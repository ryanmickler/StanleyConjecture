import StanleyConj.Hook21BddFan

/-!
# The character formula for the hook window

We specialize `notes/hook_family/hook_family_nonnegativity.md`, commit `888bde9`, §2, (1)–(3),
to the physical dictionary. We replace the missing square corner by the
pivot in the index set itself. With `m+1` columns the denominator product
has `(m+1)² + 2m + 1` factors and the ordinary sign is `(-1)^m`.
-/

open SymFun YoungDiagram

noncomputable section

namespace UnionCorr.Zeta.HookFan

open Hook21Mac

/-- The square with its corner replaced by the pivot, followed by the even
and odd edges of the path. Equal characters retain distinct indices. -/
abbrev Index (m : ℕ) :=
  (Fin (m + 1) × Fin (m + 1)) ⊕ Fin (m + 1) ⊕ Fin m

/-- Removing the `2m` basis elements of a full cone leaves `(m+1)²+1` labels. -/
theorem card_index (m : ℕ) : Fintype.card (Index m) = (m + 1) ^ 2 + 1 + 2 * m := by
  simp only [Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pow_two]
  omega

variable {μ lam : YoungDiagram} {k m : ℕ} (hn : (KTT.stripCols μ lam).card = m + 1)

local notation "c" => compCol μ lam hn
local notation "ξ" => zetaRowQ μ lam hn
local notation "C" => zetaColQ μ lam hn

/-- The omitted corner has the largest row index and smallest column index. -/
def corner (m : ℕ) : Fin (m + 1) × Fin (m + 1) := (Fin.last m, 0)

/-- The label `A_ij` of an ordinary square position. -/
def squareLabel (p : Fin (m + 1) × Fin (m + 1)) : Label :=
  if p.2 ≤ p.1 then ⟨c p.1 + 1 - c p.2, lam.colLen (c p.2) - μ.colLen (c p.1) - 1, false⟩
  else ⟨c p.2 - c p.1 - 1, μ.colLen (c p.1) - lam.colLen (c p.2) + 1, true⟩

/-- The edge `d_i` has character `t^(-h_i)` for the height `h_i` of column `i`. -/
def evenLabel (i : Fin (m + 1)) : Label :=
  ⟨0, lam.colLen (c i) - μ.colLen (c i), true⟩

/-- The edge `s_{i+1}` uses the column distance and the number of unused
rows between successive strip components. -/
def oddLabel (i : Fin m) : Label :=
  ⟨c i.succ - c i.castSucc, μ.colLen (c i.castSucc) - lam.colLen (c i.succ), false⟩

/-- The slice characters in physical coordinates. The pivot at the corner
is the inverse of `qt^(k+1)`. -/
def physicalLabel (k : ℕ) : Index m → Label
  | .inl p => if p = corner m then ⟨1, k + 1, true⟩ else squareLabel hn p
  | .inr (.inl i) => evenLabel hn i
  | .inr (.inr i) => oddLabel hn i

/-- The product `W` of the edge denominators in equation (2). -/
def edgeDenominator : QQt :=
  (∏ i : Fin (m + 1), (1 - (evenLabel hn i).character)) *
    ∏ i : Fin m, (1 - (oddLabel hn i).character)

/-- Equation (2) after substituting `D=t^(-(k+2))` and `π=1/(qt^(k+1))`.
The character at the missing square corner is `τ`. The residue sum
includes the factor `(q/t)^m`. -/
def pathSeries (k : ℕ) : QQt :=
  (1 - ξ (Fin.last m) * C 0) / edgeDenominator hn *
    (-(macT ^ (k + 2))⁻¹ * ((macT / macQ)⁻¹ ^ m * gMacF (m + 1) ξ C (macT / macQ)) +
      (1 - (macT ^ (k + 2))⁻¹) / (macQ * macT ^ (k + 1) - 1))

/-- The signed character at a square position is `ξ_i C_j` on either
triangle. The sign determines which monomial occurs in the ordinary hook. -/
theorem square_character (hs : KTT.IsVerticalStrip μ lam) (i j : Fin (m + 1)) :
    (squareLabel hn (i,j)).character = ξ i * C j := by
  rw [row_mul_col]
  by_cases h : j ≤ i
  · have hc := (compCol_strictMono μ lam hn).monotone h
    have he := (ff_lt_ee hn i).trans_le (lam.colLen_anti _ _ hc)
    simp only [squareLabel, if_pos h, Label.character, Label.h, Bool.false_eq_true, if_false]
    rw [← zpow_natCast macQ, ← zpow_natCast macT]
    congr 2 <;> omega
  · have hc := compCol_strictMono μ lam hn (lt_of_not_ge h)
    have he := ee_le_ff hn hs (lt_of_not_ge h)
    simp only [squareLabel, if_neg h, Label.character, Label.h, if_true]
    rw [mul_inv, ← zpow_natCast macQ, ← zpow_natCast macT, ← zpow_neg, ← zpow_neg]
    congr 2 <;> omega

/-- The product of the square hooks before replacing the corner is `U_n`. -/
theorem prod_squareLabel (hs : KTT.IsVerticalStrip μ lam) :
    (∏ p, (1 - (squareLabel hn p).h)) = UnFn (m + 1) ξ C := by
  apply Finset.prod_congr rfl
  rintro ⟨i,j⟩ _
  change _ = if j ≤ i then 1 - ξ i * C j else 1 - (ξ i * C j)⁻¹
  rw [← square_character hn hs i j]
  by_cases h : j ≤ i <;> simp [Label.character, squareLabel, h]

/-- The product over all square positions other than the corner. -/
def puncturedSquare : QQt :=
  ∏ p ∈ Finset.univ.erase (corner m), (1 - (squareLabel hn p).h)

/-- Reinstating the corner restores `U_n`. -/
theorem corner_mul_punctured (hs : KTT.IsVerticalStrip μ lam) :
    (1 - ξ (Fin.last m) * C 0) * puncturedSquare hn = UnFn (m + 1) ξ C := by
  rw [← prod_squareLabel hn hs, ← Finset.mul_prod_erase _
    (fun p => 1 - (squareLabel hn p).h) (Finset.mem_univ (corner m)),
    ← square_character hn hs (Fin.last m) 0]
  have he : (squareLabel hn (corner m)).character = (squareLabel hn (corner m)).h := by
    simp [squareLabel, corner, Label.character]
  rw [show (Fin.last m, (0 : Fin (m + 1))) = corner m from rfl, he]
  rfl

/-- Edge denominators are nonzero. Even edges have positive height and
odd edges have positive column distance. -/
theorem edgeDenominator_ne : edgeDenominator hn ≠ 0 := by
  apply mul_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    have hi := ff_lt_ee hn i
    have h := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0)
      (j := lam.colLen (c i) - μ.colLen (c i)) (Or.inr (by omega))
    simpa only [evenLabel, Label.character, Label.h, if_true, ne_eq, sub_eq_zero,
      eq_comm (a := (1 : QQt)), inv_eq_one] using h
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    have hi := compCol_strictMono μ lam hn (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    exact one_sub_macQ_pow_mul_macT_pow_ne_zero (i := c i.succ - c i.castSucc)
      (j := μ.colLen (c i.castSucc) - lam.colLen (c i.succ)) (Or.inl (by omega))

/-- Reversing all even edges contributes `(-1)^(m+1)t^(k+2)`.
The exponent of `t` is the sum of the component heights. -/
private theorem prod_even (hs : KTT.IsVerticalStrip μ lam)
    (hsize : lam.size = μ.size + (k + 2)) :
    (∏ i : Fin (m + 1), (1 - (evenLabel hn i).h)) =
      (-1 : QQt) ^ (m + 1) * macT ^ (k + 2) *
        ∏ i : Fin (m + 1), (1 - (evenLabel hn i).character) := by
  have hh : (∏ i : Fin (m + 1), (evenLabel hn i).h) = macT ^ (k + 2) := by
    simp only [evenLabel, Label.h, pow_zero, one_mul]
    rw [← prod_stripCols hn (fun j => macT ^ (lam.colLen j - μ.colLen j)),
      Finset.prod_pow_eq_pow_sum, ← KTT.card_skew_eq_sum,
      Finset.card_sdiff_of_subset (cells_subset_iff.mpr hs.1)]
    unfold YoungDiagram.size at hsize
    rw [hsize, Nat.add_sub_cancel_left]
  simp_rw [Label.reverse]
  rw [Finset.prod_mul_distrib, ← hh]
  congr 1
  change (∏ i : Fin (m + 1), -(evenLabel hn i).h) = _
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- The ordinary product after the pivot replacement, with the edge
denominators left in their signed orientations. -/
private theorem prod_labels (hs : KTT.IsVerticalStrip μ lam)
    (hsize : lam.size = μ.size + (k + 2)) :
    (∏ i : Index m, (1 - (physicalLabel hn k i).h)) =
      (1 - macQ * macT ^ (k + 1)) * puncturedSquare hn *
      ((-1 : QQt) ^ (m + 1) * macT ^ (k + 2) * edgeDenominator hn) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  rw [← Finset.mul_prod_erase _ (fun p => 1 - (physicalLabel hn k (.inl p)).h)
    (Finset.mem_univ (corner m))]
  have he : (∏ p ∈ Finset.univ.erase (corner m), (1 - (physicalLabel hn k (.inl p)).h)) =
      puncturedSquare hn := by
    refine Finset.prod_congr rfl ?_
    intro p hp
    simp [physicalLabel, (Finset.mem_erase.mp hp).1]
  rw [he]
  have hp : (physicalLabel hn k (.inl (corner m))).h = macQ * macT ^ (k + 1) := by
    simp [physicalLabel, Label.h]
  rw [hp, edgeDenominator, ← mul_assoc ((-1 : QQt) ^ (m + 1) * _), ← prod_even hn hs hsize]
  rfl

/-- For `m+1` active columns, write the Macdonald window as the product of
the rational path series, all ordinary binomials `1-h` and the sign `(-1)^m`.
The pivot replaces the missing corner of the square. This is equation (3)
in ordinary hook signs. Keeping the full rational function retains the
powers of `γ` that disappear in the Jack limit. -/
theorem PMacF_eq_pathSeries (hL : LShaped μ lam k) :
    PMacF (m + 1) ξ C (macT / macQ) =
      (-1 : QQt) ^ m * (∏ i : Index m, (1 - (physicalLabel hn k i).h)) * pathSeries hn k := by
  rw [PMacF_of_vertical hn hL.1 hL.2.1 (Nat.succ_pos _), Nat.add_sub_cancel,
    ← corner_mul_punctured hn hL.1, prod_labels hn hL.1 hL.2.1, pathSeries]
  have hsign : (-1 : QQt) ^ m * (-1) ^ (m + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  have hp : macQ * macT ^ (k + 1) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact Ne.symm (sub_ne_zero.mp (by simpa using
      one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := k + 1) (Or.inl one_ne_zero)))
  have ht := macT_ne_zero
  have hw := edgeDenominator_ne hn
  generalize (macT / macQ)⁻¹ ^ m * gMacF (m + 1) ξ C (macT / macQ) = χ
  generalize 1 - ξ (Fin.last m) * C 0 = A
  generalize puncturedSquare hn = U
  have group_sign (a b d w : QQt) :
      (-1 : QQt) ^ m * (a * b * ((-1) ^ (m + 1) * d * w)) = -(a * b * (d * w)) := by
    calc
      _ = ((-1 : QQt) ^ m * (-1) ^ (m + 1)) * (a * b * (d * w)) := by ring
      _ = _ := by rw [hsign, neg_one_mul]
  rw [group_sign]
  field_simp
  ring

/-- With `m+1 ≥ 3` active columns, the physical path series in (2) has
a finite rational expansion. The support of each term has `2m` labels,
exactly `m` of them inverted. These counts concern the denominator. The
`(m+1)²+1` complementary labels become the normalized window hooks.
`HookFan.WindowExpansion_holds` in `Hook21BddTarget` proves this claim
using §§3–6 of `notes/hook_family/hook_family_nonnegativity.md` at `48dbb74`. -/
def WindowExpansion : Prop :=
  ∀ (μ lam : YoungDiagram) (k m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1),
    LShaped μ lam k → Nonempty (ConeSum m (physicalLabel hn k) (pathSeries hn k))

/-- The expansion of the path series suffices for the normalized window sign.
The ambient product, its sign, and its number of factors are proved here. -/
theorem window_of_expansion (h : WindowExpansion) : BddHook21Window := by
  intro μ lam k n hn hL
  cases n with
  | zero =>
    have h3 := hL.2.2
    omega
  | succ m =>
    obtain ⟨E⟩ := h μ lam k m hn hL
    rw [PMacF_eq_pathSeries hn hL]
    exact E.nonneg (card_index m)

/-- A balanced expansion of the path series implies Ben Dali–D'Adderio
nonnegativity for the entire hook family. The direct Pieri factorization
of `Hook21BddResidue` supplies the comparison to the physical Macdonald coefficient. -/
theorem bdd_hook21_of_expansion (h : WindowExpansion) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k :=
  bdd_hook21_of_window (window_of_expansion h)

end UnionCorr.Zeta.HookFan
