import StanleyConj.MacdonaldColumnEmbedding

/-!
# Polynomiality of lowering on a block of variables

Write each power sum as its sum on the block plus its sum on the
complement. The second term is fixed by every shift in the block.
For the first term use the full-alphabet result `value_lower` in the
smaller alphabet and transport it by `embed_lower`. This works even
after a simultaneous shift of any letters outside the block.
-/

noncomputable section
open Finset MvPolynomial YoungDiagram
namespace SymFun.ColumnSplit

variable {m n : ℕ} {P : YoungDiagram → SymFun QQt}

/-- A shift outside a subalphabet fixes every polynomial in its letters. -/
theorem shift_outside (e : Fin m ↪ Fin n) {J : Finset (Fin n)}
    (hd : Disjoint J (univ.map e)) (f : Alphabet m) :
    shiftOp macQ J (rename e f) = rename e f := by
  have h : (shiftOp macQ J).comp (rename e) = rename e := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have hi : e i ∉ J := fun h => Finset.disjoint_left.mp hd h (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
    simp only [AlgHom.comp_apply, rename_X, shiftOp_X, hi, ↓reduceIte]
  exact congrArg (fun φ : Alphabet m →ₐ[QQt] Alphabet n => φ f) h

/-- To check an additive property of a stable function evaluated on n
letters, one may check products of stable functions on the subalphabet
with polynomials fixed by all shifts on that subalphabet. -/
theorem subalphabet_induction (e : Fin m ↪ Fin n) (p : Alphabet n → Prop)
    (ha : ∀ x y, p x → p y → p (x+y))
    (hm : ∀ (g : SymFun QQt) (u : Alphabet n),
      (∀ S ⊆ univ.map e, shiftOp macQ S u = u) → p (rename e (toPoly m g) * u))
    (f : SymFun QQt) : p (toPoly n f) := by
  let B := univ.map e
  suffices ∀ (g : SymFun QQt) (u : Alphabet n),
      (∀ S ⊆ B, shiftOp macQ S u = u) →
      p (toPoly n f * (rename e (toPoly m g) * u)) by
    simpa using this 1 1 (by simp)
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro g u hu
    have hc (r : ℕ) : toPoly r (C a) = C a := (toPoly r).commutes a
    have h := hm g (C a * u) (by
      intro S hs
      rw [map_mul, hu S hs, show shiftOp macQ S (C a) = C a from (shiftOp macQ S).commutes a])
    rw [hc, mul_left_comm]
    exact h
  | add f f' ih ih' =>
    intro g u hu
    rw [map_add, add_mul]
    exact ha _ _ (ih g u hu) (ih' g u hu)
  | mul_X f k ih =>
    intro g u hu
    let v : Alphabet n := ∑ i ∈ Bᶜ, X i ^ (k : ℕ)
    have he : toPoly n (X k) = rename e (toPoly m (X k)) + v := by
      simp only [toPoly, aeval_X, psum, map_sum, map_pow, rename_X]
      rw [← sum_add_sum_compl B]
      simp only [v, B, sum_map]
    have hv : ∀ S ⊆ B, shiftOp macQ S (v*u) = v*u := by
      intro S hs
      rw [map_mul, hu S hs]
      congr 1
      unfold v
      rw [map_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ∉ S := fun h => mem_compl.mp hi (hs h)
      simp only [map_pow, shiftOp_X, hi', ↓reduceIte]
    rw [map_mul, he, mul_add, add_mul]
    apply ha
    · have h := ih (X k * g) u hu
      rw [map_mul, map_mul, mul_assoc _ _ u] at h
      rw [mul_assoc (toPoly n f)]
      exact h
    · rw [mul_assoc, mul_left_comm v]
      exact ih g (v*u) hv

/-- A polynomial fixed by each of the block shifts factors out of
lowering, including the division by the product of the letters. -/
theorem lower_mul_fixed (B : Finset (Fin n)) (f u : Alphabet n)
    (hu : ∀ S ⊆ B, shiftOp macQ S u = u) :
    lower B (f*u) = lower B f * algebraMap (Alphabet n) (Localized n) u := by
  rw [lower, lower, div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  simp only [map_mul, hu S (mem_powerset.mp hS)]
  ac_rfl

/-- Full-alphabet lowering is polynomial. Use the finite expansion for
a column of height m to extract a polynomial representative. -/
theorem lower_univ_regular (hp : IsMacdonaldP macQ macT P) (m : ℕ) (g : SymFun QQt) :
    ∃ p : Alphabet m, algebraMap (Alphabet m) (Localized m) p =
      lower univ (toPoly m g) := by
  suffices ∀ lam : YoungDiagram, ∃ p : Alphabet lam.length,
      algebraMap (Alphabet lam.length) (Localized lam.length) p =
        lower univ (toPoly lam.length g) by
    have hl : (rect 1 m).length = m := colLen_zero_rect_one m
    rw [← hl]
    exact this _
  intro lam
  obtain ⟨c, hc, _⟩ := value_lower hp g lam
  exact ⟨_, hc⟩

/-- Lowering a stable function on B gives a polynomial even after a
simultaneous shift on disjoint letters J. No degree or length bound is needed. -/
theorem lower_block_regular (hp : IsMacdonaldP macQ macT P)
    {J B : Finset (Fin n)} (hd : Disjoint J B) (f : SymFun QQt) :
    ∃ p : Alphabet n, algebraMap (Alphabet n) (Localized n) p =
      lower B (shiftOp macQ J (toPoly n f)) := by
  let e := (B.orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = B := B.map_orderEmbOfFin_univ rfl
  rw [← he] at hd ⊢
  refine subalphabet_induction e (fun x => ∃ p : Alphabet n,
    algebraMap (Alphabet n) (Localized n) p = lower (univ.map e) (shiftOp macQ J x)) ?_ ?_ f
  · rintro x y ⟨p, hp'⟩ ⟨q, hq⟩
    exact ⟨p+q, by rw [map_add, map_add, lower_add, hp', hq]⟩
  intro g u hu
  have hv : ∀ S ⊆ univ.map e, shiftOp macQ S (shiftOp macQ J u) = shiftOp macQ J u := by
    intro S hs
    have h := hd.mono_right hs
    rw [shift_disjoint h, union_comm, ← shift_disjoint h.symm, hu S hs]
  obtain ⟨p, h⟩ := lower_univ_regular hp B.card g
  refine ⟨rename e p * shiftOp macQ J u, ?_⟩
  rw [map_mul, map_mul, shift_outside e hd, lower_mul_fixed _ _ _ hv,
    ← embed_apply, h, embed_lower]

end SymFun.ColumnSplit
