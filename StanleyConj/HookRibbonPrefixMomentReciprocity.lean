import StanleyConj.HookRibbonPrefixMomentOrder

/-!
# Reciprocity of pinned arrays

This is the linear-extension proof in `prefix_count.md` §6 at `6ea539c`.
The additive degree need only be positive on nonzero weak arrays.
No transitive-closure or finiteness condition on the set of arrays is assumed.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixMoment

open Finset

variable {ι : Type} {d : ℕ} {E : ι → ι → Prop} {p : ι}
  {l x : ι → ℤ} {s : Bool}

/-- If the pin is fixed, consecutive differences determine the array. -/
theorem eq_of_steps (e : Extension E d) {y : ι → ℤ}
    (hp : x p = y p) (h : ∀ i : Fin d, x (e.val i.succ) - x (e.val i.castSucc) =
      y (e.val i.succ) - y (e.val i.castSucc)) : x = y := by
  have aux (i : Fin (d+1)) : x (e.val i) - y (e.val i) = x (e.val 0) - y (e.val 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => have := h i; omega
  have hz := aux (e.val.symm p)
  rw [Equiv.apply_symm_apply,hp,sub_self] at hz
  funext j
  have h' := aux (e.val.symm j)
  rw [Equiv.apply_symm_apply,← hz] at h'
  exact sub_eq_zero.mp h'

/-- The free gaps of a sorted array reconstruct it. -/
theorem fill_exists (e : Extension E d) (hp : x p = 0)
    (h : StrictMono (key s l x ∘ e.val)) :
    ∃ g : Fin d → ℕ, fill s p l e g = x := by
  refine ⟨fun i => (x (e.val i.succ) - x (e.val i.castSucc) - required s l e i).toNat,
    eq_of_steps e ((fill_pin _ p _ _ _).trans hp.symm) ?_⟩
  intro i
  rw [fill_diff]
  have := (sorted_iff e).mp h i
  omega

/-- Cost of the mandatory rises in the given extension. -/
def base (c : (ι → ℤ) →+ ℤ) (p : ι) (s : Bool) (l : ι → ℤ) (e : Extension E d) :=
  ∑ i, c (rise p e i) * required s l e i

/-- The two base costs account for one unit per gap. -/
theorem base_add (c : (ι → ℤ) →+ ℤ) (p : ι) (hl : Function.Injective l) (e : Extension E d) :
    base c p true l e + base c p false l e = ∑ i, c (rise p e i) := by
  unfold base
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add,required_add hl,mul_one]

/-- The degree of a filling is affine linear in the free gaps. -/
theorem cost_fill (c : (ι → ℤ) →+ ℤ) (p : ι) (s : Bool) (l : ι → ℤ) (e : Extension E d)
    (g : Fin d → ℕ) :
    c (fill s p l e g) = base c p s l e + ∑ i, c (rise p e i) * g i := by
  unfold fill base
  rw [map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,zsmul_eq_mul,Int.cast_id]; ring

/-- Arrays satisfying the prescribed order constraints through degree n. -/
abbrev Arrays (E : ι → ι → Prop) (p : ι) (c : (ι → ℤ) →+ ℤ) (s : Bool) (n : ℤ) :=
  {x : ι → ℤ // Fits E p s x ∧ c x ≤ n}

/-- Gap vectors on one extension through degree n. -/
abbrev Vectors (c : (ι → ℤ) →+ ℤ) (p : ι) (s : Bool) (l : ι → ℤ) (n : ℤ)
    (e : Extension E d) :=
  Ball univ (fun i => c (rise p e i)) (n - base c p s l e)

variable {c : (ι → ℤ) →+ ℤ} {n : ℤ}

/-- Fill the pinned entries from a bounded gap vector. -/
def fromVectors (he : ∀ i j, E i j → l i < l j)
    (v : Σ e : Extension E d, Vectors c p s l n e) : Arrays E p c s n :=
  ⟨fill s p l v.1 v.2.val,
    fits_of_sorted he (fill_sorted _ _ _ _ _) (fill_pin _ _ _ _ _),by
      rw [cost_fill,add_comm]
      exact le_sub_iff_add_le.mp v.2.property.2⟩

/-- Distinct enumerations or different free gaps give different arrays. -/
theorem fromVectors_injective (hl : Function.Injective l) (he : ∀ i j, E i j → l i < l j) :
    Function.Injective (fromVectors (d := d) (c := c) (p := p) (s := s) (n := n) he) := by
  rintro ⟨e,g⟩ ⟨e',g'⟩ h
  have eq : fill s p l e g.val = fill s p l e' g'.val := congrArg Subtype.val h
  have ee : e = e' := extension_unique hl (fill_sorted s p l e g.val) (by
    rw [eq]; exact fill_sorted _ _ _ _ _)
  subst e'
  have gg : g = g' := by
    apply Subtype.ext
    funext i
    have heq := fill_diff s p l e g.val i
    rw [eq,fill_diff] at heq
    omega
  rw [gg]

/-- Every bounded array is recovered on the extension sorted by its keys. -/
theorem fromVectors_surjective [Fintype ι] (hd : Fintype.card ι = d+1)
    (hl : Function.Injective l) (he : ∀ i j, E i j → l i < l j) :
    Function.Surjective (fromVectors (d := d) (c := c) (p := p) (s := s) (n := n) he) := by
  rintro ⟨x,hx,hc⟩
  obtain ⟨e,hs⟩ := exists_extension hd hl he hx
  obtain ⟨g,hg⟩ := fill_exists e hx.1 hs
  refine ⟨⟨e,g,fun i hi => False.elim (hi (mem_univ i)),?_⟩,Subtype.ext hg⟩
  rw [← hg,cost_fill,add_comm] at hc
  exact le_sub_iff_add_le.mpr hc

/-- Cumulative integer count of the bounded pinned arrays. -/
def count (E : ι → ι → Prop) (p : ι) (c : (ι → ℤ) →+ ℤ) (s : Bool) (n : ℤ) : ℤ :=
  Nat.card (Arrays E p c s n)

/-- Cumulative counts split into a sum over common extensions of the edges. -/
theorem count_eq [Fintype ι] (hd : Fintype.card ι = d+1) [Fintype (Extension E d)]
    (hl : Function.Injective l) (he : ∀ i j, E i j → l i < l j)
    (hc : ∀ x, Fits E p false x → x ≠ 0 → 0 < c x) (s : Bool) (n : ℤ) :
    count E p c s n = ∑ e : Extension E d,
      gaps univ (fun i => c (rise p e i)) (n - base c p s l e) := by
  have fin (e : Extension E d) : Finite (Vectors c p s l n e) :=
    ball_finite (w := fun i => c (rise p e i)) (fun i =>
      hc _ (rise_valid p e i).1 (rise_valid p e i).2) _ _
  let a : (Σ e : Extension E d, Vectors c p s l n e) ≃ Arrays E p c s n :=
    Equiv.ofBijective (fromVectors he)
      ⟨fromVectors_injective hl he,fromVectors_surjective hd hl he⟩
  unfold count gaps
  rw [← Nat.card_congr a,Nat.card_sigma, Nat.cast_sum]

/-- **Pinned-array reciprocity.** Complementary tie orders enumerate weak and
strict arrays on the same finite vertex set and with the same degree costs. -/
theorem count_reciprocal [Fintype ι] (hd : Fintype.card ι = d+1)
    (hl : Function.Injective l) (he : ∀ i j, E i j → l i < l j)
    (hc : ∀ x, Fits E p false x → x ≠ 0 → 0 < c x) :
    Reciprocal d (count E p c true) (count E p c false) := by
  classical
  let := Fintype.ofFinite (Extension E d)
  simp_rw [funext (count_eq hd hl he hc true),funext (count_eq hd hl he hc false)]
  apply Reciprocal.sum
  intro e _
  simpa only [card_univ,Fintype.card_fin] using
    gaps_reciprocal (w := fun i => c (rise p e i))
      (fun i => hc _ (rise_valid p e i).1 (rise_valid p e i).2)
      univ _ _ (base_add c p hl e)

end SymFun.HookRibbon.Circular.PrefixMoment
