import StanleyConj.HookRibbonInitialOrder

/-!
# Signed length and restriction to one triangular line

Codex, `bdd_circular_chains.md` §2, Lemma 3, at 52e4bc7. An entry of
either full matrix can be indexed in the coordinates of either line,
whether or not it points right there. For a fixed signed weight the
terms entirely on the chosen line minimize total length.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset
open scoped MonomialOrder

variable {p : ℕ}

/-- The matrix coordinate with source `i`, target `j` and colour `t`
in the indexing of the specified line. This is defined on the full square. -/
def lineEntry (pos t : Bool) (i j : Fin p) : NCoord p :=
  if pos then (if t then .B j i else .A j i)
  else (if t then .A j.rev i.rev else .B j.rev i.rev)

/-- Which rank applies to a colour on a chosen line. -/
def lineRank (a b : ℕ) (pos t : Bool) : ℕ :=
  if pos then (if t then b else a) else (if t then a else b)

/-- The full square restricts to the sites of the chosen line. -/
theorem lineEntry_site (pos : Bool) (s : LSite p) :
    lineEntry pos s.col s.src s.tgt = siteCoord (if pos then .inl s else .inr s) := by
  cases pos <;> rfl

/-- On a valid arrow the line indexing recovers the original two
indices and colour. -/
theorem lineArrow_entry (pos t : Bool) (i j : Fin p) (h : i.val + t.toNat ≤ j.val) :
    lineArrow (lineEntry pos t i j) = ⟨(t,i,j), h⟩ := by
  let s : LSite p := ⟨(t,i,j), h⟩
  change lineArrow (lineEntry pos s.col s.src s.tgt) = s
  rw [lineEntry_site]
  have he (z : Site p) : coordSite (siteCoord z) = z := siteEquiv.left_inv z
  rw [lineArrow, he]
  cases pos <;> rfl

/-- Length is strictly positive for every coordinate, including the
two types of nearest neighbours. -/
theorem arrowLength_pos (c : NCoord p) : 0 < arrowLength c := by
  have h : (lineArrow c).src.val + (lineArrow c).col.toNat ≤ (lineArrow c).tgt.val :=
    (lineArrow c).property
  unfold arrowLength
  omega

/-- Length counted positively on the selected line and negatively on
the other line. -/
def signedStep (pos : Bool) (c : NCoord p) : ℤ :=
  if sitePos (coordSite c) = pos then (arrowLength c : ℤ) else -(arrowLength c : ℤ)

/-- Reversal exchanges the colours and reverses both indices. -/
theorem lineEntry_flip (pos t : Bool) (i j : Fin p) :
    lineEntry (!pos) (!t) i.rev j.rev = lineEntry pos t i j := by
  cases pos <;> cases t <;> simp [lineEntry]

/-- A valid site has the specified sign. -/
theorem lineEntry_on (pos t : Bool) (i j : Fin p) (h : i.val + t.toNat ≤ j.val) :
    sitePos (coordSite (lineEntry pos t i j)) = pos := by
  let s : LSite p := ⟨(t,i,j), h⟩
  change sitePos (coordSite (lineEntry pos s.col s.src s.tgt)) = pos
  have he (z : Site p) : coordSite (siteCoord z) = z := siteEquiv.left_inv z
  rw [lineEntry_site, he]
  cases pos <;> rfl

/-- Every invalid pair of indices becomes valid on reversal. -/
theorem reverse_valid (t : Bool) (i j : Fin p) (h : ¬i.val + t.toNat ≤ j.val) :
    i.rev.val + (!t).toNat ≤ j.rev.val := by
  cases t <;> simp only [Fin.val_rev, Bool.not_true, Bool.not_false, Bool.toNat_false,
    Bool.toNat_true] at * <;> omega

/-- The sign test on the full matrix agrees with the triangular bound
on its indices in the selected line. -/
theorem lineEntry_on_iff (pos t : Bool) (i j : Fin p) :
    sitePos (coordSite (lineEntry pos t i j)) = pos ↔ i.val + t.toNat ≤ j.val := by
  refine ⟨fun he => ?_, lineEntry_on pos t i j⟩
  by_contra hn
  rw [← lineEntry_flip pos t, lineEntry_on _ _ _ _ (reverse_valid t i j hn)] at he
  cases pos <;> contradiction

/-- In the full square signed length is a difference of positions.
This formula includes entries on the opposite line. -/
theorem signedStep_entry (pos t : Bool) (i j : Fin p) :
    signedStep pos (lineEntry pos t i j) =
      (2 * (j.val : ℤ) + 1) - (2 * (i.val : ℤ) + 2 * t.toNat) := by
  rw [signedStep, arrowLength]
  by_cases h : i.val + t.toNat ≤ j.val
  · rw [ite_eq_left (lineEntry_on pos t i j h), lineArrow_entry pos t i j h]
    change ((2*j.val + 1 - (2*i.val + 2*t.toNat) : ℕ) : ℤ) = _
    omega
  · rw [ite_eq_right (mt (lineEntry_on_iff pos t i j).mp h), ← lineEntry_flip pos t,
      lineArrow_entry _ _ _ _ (reverse_valid t i j h)]
    change -((2*j.rev.val + 1 - (2*i.rev.val + 2*(!t).toNat) : ℕ) : ℤ) = _
    cases t <;> simp only [Fin.val_rev, Bool.not_true, Bool.not_false, Bool.toNat_false,
      Bool.toNat_true] at * <;> omega

/-- Total signed distance of a monomial in the chosen orientation. -/
def signedLength (pos : Bool) : (NCoord p →₀ ℕ) →+ ℤ := Finsupp.weight (signedStep pos)

/-- Every variable with positive multiplicity lies on this line. -/
def OnLine (pos : Bool) (d : NCoord p →₀ ℕ) : Prop :=
  ∀ c ∈ d.support, sitePos (coordSite c) = pos

/-- Total length bounds signed length. -/
theorem signedLength_le (pos : Bool) (d : NCoord p →₀ ℕ) :
    signedLength pos d ≤ (totalLength d : ℤ) := by
  rw [signedLength, totalLength, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine sum_le_sum fun c _ => ?_
  simp only [nsmul_eq_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by unfold signedStep; split <;> omega) (by positivity)

/-- Equality with signed distance characterizes monomials entirely on
one line, even with repeated variables. -/
theorem signedLength_eq_iff (pos : Bool) (d : NCoord p →₀ ℕ) :
    signedLength pos d = (totalLength d : ℤ) ↔ OnLine pos d := by
  rw [signedLength, totalLength, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro he c hc
    by_contra hn
    apply (ne_of_lt _ ) he
    refine sum_lt_sum (fun k _ => ?_) ⟨c, hc, ?_⟩
    · simp only [nsmul_eq_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by unfold signedStep; split <;> omega) (by positivity)
    · have hpos := arrowLength_pos c
      have hd : 0 < d c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
      simp only [nsmul_eq_mul, Nat.cast_mul, signedStep, ite_eq_right hn]
      exact mul_lt_mul_of_pos_left (by omega) (by positivity)
  · intro h
    refine sum_congr rfl fun c hc => ?_
    simp [signedStep, h c hc]

/-- Any term using the other line loses to a term on the selected line
in the same ordinary and signed degree, independently of the tie order. -/
theorem precedes_of_offLine (m : MonomialOrder.{0,0} (NCoord p))
    {pos : Bool} {d e : NCoord p →₀ ℕ} (hd : d.degree = e.degree)
    (hs : signedLength pos d = signedLength pos e) (h : ¬OnLine pos d) (he : OnLine pos e) :
    d ≺[chainOrderWith m] e := by
  apply (chainOrderWith_lt_iff m d e).mpr
  refine .inr ⟨hd, .inl ?_⟩
  have := (signedLength_le pos d).lt_of_ne (mt (signedLength_eq_iff pos d).mp h)
  rw [hs, (signedLength_eq_iff pos e).mpr he] at this
  exact_mod_cast this

end SymFun.HookRibbon.Circular
