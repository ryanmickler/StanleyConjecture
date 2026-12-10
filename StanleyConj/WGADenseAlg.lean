import StanleyConj.WGADenseDefs
import StanleyConj.WGAChartGen

/-!
# Proposition 5.2 of the window germ note: irreducible subsets of `ℂ^σ`

Proves general facts on irreducible subsets of `ℂ^σ` for the proof of Proposition 5.2
(`prop:dense`) of `window_germ_algebraic.tex` (called the note below), with irreducibility in the
form `IsIrrSet` (a product of two polynomials vanishes on the set only if a factor does).

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished),
Proposition 5.2. The facts here are elementary and proved from the definitions.

* `IsFrac d φ`: the coordinates of the map `φ` are polynomials divided by powers of `d`, at the
  points where `d ≠ 0`; `IsFrac.poly`: the composite of a polynomial with such a map is again a
  polynomial divided by a power of `d`; `IsFrac.comp`: composites of such maps.
* `isIrrSet_comp_equiv`: irreducibility is preserved by a permutation of the coordinates.
* `isIrrSet_prod`: if `N ⊆ ℂ^σ` is irreducible, so is `N × ℂ^τ`.
* `isIrrSet_of_cover`: if `Y` is covered by the images of the open subsets `D_i ≠ 0` of an
  irreducible set `W` under maps `Φ_i` with denominators `D_i`, and two of the maps agree where both
  are defined, then `Y` is irreducible.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

namespace DenseAlg

noncomputable section

variable {σ τ υ : Type*}

/-- The coordinates of `φ` are polynomials divided by powers of `d` at the points where `d ≠ 0`:
for each coordinate `t` there are a polynomial `p` and `k` with `φ(x)_t · d(x)^k = p(x)` whenever
`d(x) ≠ 0`. -/
def IsFrac (d : MvPolynomial σ ℂ) (φ : (σ → ℂ) → (τ → ℂ)) : Prop :=
  ∀ t, ∃ (p : MvPolynomial σ ℂ) (k : ℕ), ∀ x, eval x d ≠ 0 → φ x t * eval x d ^ k = eval x p

/-- The composite `f ∘ φ` of a polynomial with a map with the denominator `d` is a polynomial
divided by a power of `d`. -/
theorem IsFrac.poly {d : MvPolynomial σ ℂ} {φ : (σ → ℂ) → (τ → ℂ)} (hφ : IsFrac d φ)
    (f : MvPolynomial τ ℂ) : ∃ (F : MvPolynomial σ ℂ) (k : ℕ), ∀ x, eval x d ≠ 0 →
      eval (φ x) f * eval x d ^ k = eval x F := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun x _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨F, k, hF⟩ := hf
    obtain ⟨G, l, hG⟩ := hg
    refine ⟨F * d ^ l + G * d ^ k, k + l, fun x hx => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hF x hx, ← hG x hx]
    ring
  | mul_X f t hf =>
    obtain ⟨F, k, hF⟩ := hf
    obtain ⟨p, l, hp⟩ := hφ t
    refine ⟨F * p, k + l, fun x hx => ?_⟩
    rw [map_mul, map_mul, eval_X, ← hF x hx, ← hp x hx]
    ring

/-- The composite of two maps with denominators `d` and `e` has the denominator `d · E`, where
`E = d^K · (e ∘ φ)` is the numerator of `e ∘ φ`. -/
theorem IsFrac.comp {d : MvPolynomial σ ℂ} {φ : (σ → ℂ) → (τ → ℂ)} (hφ : IsFrac d φ)
    {e : MvPolynomial τ ℂ} {ψ : (τ → ℂ) → (υ → ℂ)} (hψ : IsFrac e ψ) :
    ∃ (E : MvPolynomial σ ℂ) (K : ℕ),
      (∀ x, eval x d ≠ 0 → eval (φ x) e * eval x d ^ K = eval x E) ∧ IsFrac (d * E) (ψ ∘ φ) := by
  obtain ⟨E, K, hE⟩ := hφ.poly e
  refine ⟨E, K, hE, fun u => ?_⟩
  obtain ⟨p, k, hp⟩ := hψ u
  obtain ⟨P, l, hP⟩ := hφ.poly p
  refine ⟨P * d ^ (K * k + k) * E ^ l, k + l, fun x hx => ?_⟩
  rw [map_mul] at hx
  have hd : eval x d ≠ 0 := left_ne_zero_of_mul hx
  have hEx : eval x E ≠ 0 := right_ne_zero_of_mul hx
  have he : eval (φ x) e ≠ 0 := by
    intro h
    rw [← hE x hd, h, zero_mul] at hEx
    exact hEx rfl
  simp only [Function.comp_apply, map_mul, map_pow]
  rw [← hP x hd, ← hp (φ x) he, ← hE x hd, mul_pow, pow_add, pow_add, mul_pow, ← pow_mul]
  ring

/-- Irreducibility is preserved by a permutation `j` of the coordinates. -/
theorem isIrrSet_comp_equiv {N : Set (σ → ℂ)} (hN : IsIrrSet N) (j : σ ≃ τ) :
    IsIrrSet {x : τ → ℂ | x ∘ j ∈ N} := by
  intro f g hfg
  have key : ∀ (h : MvPolynomial τ ℂ) (x : τ → ℂ),
      eval (x ∘ j) (rename j.symm h) = eval x h := by
    intro h x
    rw [eval_rename]
    have hx : (x ∘ j) ∘ j.symm = x := by
      funext t
      simp
    rw [hx]
  have hfg' : ∀ w ∈ N, eval w (rename j.symm f * rename j.symm g) = 0 := by
    intro w hw
    have hx : (w ∘ j.symm) ∘ j = w := by
      funext s
      simp
    rw [← map_mul, ← hx, key]
    exact hfg _ (by rw [Set.mem_setOf_eq, hx]; exact hw)
  rcases hN _ _ hfg' with h | h
  · exact Or.inl fun x hx => by rw [← key]; exact h _ hx
  · exact Or.inr fun x hx => by rw [← key]; exact h _ hx

/-- The polynomial in the coordinates `τ` obtained from `h` by fixing the coordinates `σ` at `n`. -/
def fixLeft (n : σ → ℂ) (h : MvPolynomial (σ ⊕ τ) ℂ) : MvPolynomial τ ℂ :=
  aeval (Sum.elim (fun s => C (n s)) X) h

/-- The polynomial in the coordinates `σ` obtained from `h` by fixing the coordinates `τ` at `t`. -/
def fixRight (t : τ → ℂ) (h : MvPolynomial (σ ⊕ τ) ℂ) : MvPolynomial σ ℂ :=
  aeval (Sum.elim X fun s => C (t s)) h

/-- The value of `fixLeft n h` at `t ∈ ℂ^τ` is the value of `h` at the point `(n, t)`. -/
theorem eval_fixLeft (n : σ → ℂ) (h : MvPolynomial (σ ⊕ τ) ℂ) (t : τ → ℂ) :
    eval t (fixLeft n h) = eval (Sum.elim n t) h := by
  rw [fixLeft, eval_aeval_eq]
  have h1 : (fun v => eval t (Sum.elim (fun s => C (n s)) X v)) = Sum.elim n t := by
    funext a
    cases a <;> simp
  rw [h1]

/-- The value of `fixRight t h` at `n ∈ ℂ^σ` is the value of `h` at the point `(n, t)`. -/
theorem eval_fixRight (t : τ → ℂ) (h : MvPolynomial (σ ⊕ τ) ℂ) (n : σ → ℂ) :
    eval n (fixRight t h) = eval (Sum.elim n t) h := by
  rw [fixRight, eval_aeval_eq]
  have h1 : (fun v => eval n (Sum.elim X (fun s => C (t s)) v)) = Sum.elim n t := by
    funext a
    cases a <;> simp
  rw [h1]

/- Proof (source). The standard fact that the product of an irreducible set with an affine space
is irreducible (used in the note, line 734, for $N'\times\GL_S$). In TeX: let $fg$ vanish on
$N\times\mathbb C^\tau$ with $f(n_1,t_1)\neq0$ and $g(n_2,t_2)\neq0$. The polynomials
$f(n_1,\cdot)$ and $g(n_2,\cdot)$ on $\mathbb C^\tau$ are not $0$, so their product is not $0$, and
it is not $0$ at some $t_3$ (`MvPolynomial.funext`). Then $f(\cdot,t_3)g(\cdot,t_3)$ vanishes on
$N$, while $f(n_1,t_3)\neq0$ and $g(n_2,t_3)\neq0$, which contradicts the irreducibility of $N$. -/
/-- **`N × ℂ^τ` is irreducible if `N` is.** -/
theorem isIrrSet_prod {N : Set (σ → ℂ)} (hN : IsIrrSet N) :
    IsIrrSet {w : σ ⊕ τ → ℂ | w ∘ Sum.inl ∈ N} := by
  intro f g hfg
  by_contra hne
  simp only [not_or, not_forall] at hne
  obtain ⟨⟨w1, hw1, hf1⟩, ⟨w2, hw2, hg2⟩⟩ := hne
  have hw1e : Sum.elim (w1 ∘ Sum.inl) (w1 ∘ Sum.inr) = w1 := Sum.elim_comp_inl_inr w1
  have hw2e : Sum.elim (w2 ∘ Sum.inl) (w2 ∘ Sum.inr) = w2 := Sum.elim_comp_inl_inr w2
  have hne0 : fixLeft (w1 ∘ Sum.inl) f * fixLeft (w2 ∘ Sum.inl) g ≠ 0 := by
    apply mul_ne_zero
    · intro h0
      apply hf1
      have := eval_fixLeft (w1 ∘ Sum.inl) f (w1 ∘ Sum.inr)
      rw [h0, map_zero, hw1e] at this
      exact this.symm
    · intro h0
      apply hg2
      have := eval_fixLeft (w2 ∘ Sum.inl) g (w2 ∘ Sum.inr)
      rw [h0, map_zero, hw2e] at this
      exact this.symm
  obtain ⟨t3, ht3⟩ : ∃ t3 : τ → ℂ,
      eval t3 (fixLeft (w1 ∘ Sum.inl) f * fixLeft (w2 ∘ Sum.inl) g) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne0 (MvPolynomial.funext fun t => by rw [hall t, map_zero])
  rw [map_mul, eval_fixLeft, eval_fixLeft] at ht3
  have hvan : ∀ n ∈ N, eval n (fixRight t3 f * fixRight t3 g) = 0 := by
    intro n hn
    rw [map_mul, eval_fixRight, eval_fixRight, ← map_mul]
    exact hfg _ hn
  rcases hN _ _ hvan with h | h
  · have := h _ hw1
    rw [eval_fixRight] at this
    exact left_ne_zero_of_mul ht3 this
  · have := h _ hw2
    rw [eval_fixRight] at this
    exact right_ne_zero_of_mul ht3 this

/- Proof (source). Replaces the note's "`Π°` is homeomorphic to `N' × GL_S`, which is irreducible"
(line 733). In TeX: let $fg$ vanish on $Y$, with $f(\Phi_i(w_1))\neq0$ and $g(\Phi_j(w_2))\neq0$
for $w_1,w_2\in W$, $D_i(w_1)\neq0$, $D_j(w_2)\neq0$. Let $F$, $G$ be polynomials with
$F=D_i^k\,(f\circ\Phi_i)$ where $D_i\neq0$ and $G=D_j^l\,(g\circ\Phi_j)$ where $D_j\neq0$
(`IsFrac.poly`). At $w\in W$ with $D_i(w)D_j(w)\neq0$, $\Phi_i(w)=\Phi_j(w)\in Y$, so
$F(w)G(w)=D_i^kD_j^l\,(fg)(\Phi_i(w))=0$. So $FGD_iD_j$ vanishes on $W$, and by the irreducibility
of $W$ one of the four factors does; but $F(w_1)\neq0$, $G(w_2)\neq0$, $D_i(w_1)\neq0$,
$D_j(w_2)\neq0$. -/
/-- **Images of an irreducible set under maps with denominators.** Let `W ⊆ ℂ^σ` be irreducible,
and for each `i` let `Φ_i` be a map with the denominator `D_i` (`IsFrac`). Suppose that `Φ_i` maps
the points of `W` with `D_i ≠ 0` into `Y`, that every point of `Y` is of the form `Φ_i(w)` with
`w ∈ W`, `D_i(w) ≠ 0`, and that `Φ_i(w) = Φ_j(w)` whenever `w ∈ W`, `D_i(w) ≠ 0` and `D_j(w) ≠ 0`.
Then `Y` is irreducible. -/
theorem isIrrSet_of_cover {ι : Type*} {W : Set (σ → ℂ)} (hW : IsIrrSet W) {Y : Set (τ → ℂ)}
    (D : ι → MvPolynomial σ ℂ) (Φ : ι → (σ → ℂ) → (τ → ℂ)) (hfrac : ∀ i, IsFrac (D i) (Φ i))
    (hmaps : ∀ i, ∀ w ∈ W, eval w (D i) ≠ 0 → Φ i w ∈ Y)
    (hcover : ∀ y ∈ Y, ∃ i, ∃ w ∈ W, eval w (D i) ≠ 0 ∧ Φ i w = y)
    (hcompat : ∀ i j, ∀ w ∈ W, eval w (D i) ≠ 0 → eval w (D j) ≠ 0 → Φ i w = Φ j w) :
    IsIrrSet Y := by
  intro f g hfg
  by_contra hne
  simp only [not_or, not_forall] at hne
  obtain ⟨⟨y1, hy1, hf1⟩, ⟨y2, hy2, hg2⟩⟩ := hne
  obtain ⟨i, w1, hw1, hD1, rfl⟩ := hcover y1 hy1
  obtain ⟨j, w2, hw2, hD2, rfl⟩ := hcover y2 hy2
  obtain ⟨F, k, hF⟩ := (hfrac i).poly f
  obtain ⟨G, l, hG⟩ := (hfrac j).poly g
  have hT : ∀ w ∈ W, eval w (F * G * D i * D j) = 0 := by
    intro w hw
    simp only [map_mul]
    by_cases hi : eval w (D i) = 0
    · rw [hi]
      ring
    by_cases hj : eval w (D j) = 0
    · rw [hj]
      ring
    have h0 := hfg (Φ i w) (hmaps i w hw hi)
    rw [map_mul] at h0
    rw [← hF w hi, ← hG w hj, ← hcompat i j w hw hi hj]
    calc _ = (eval (Φ i w) f * eval (Φ i w) g) *
          (eval w (D i) ^ k * eval w (D j) ^ l * eval w (D i) * eval w (D j)) := by ring
      _ = 0 := by rw [h0, zero_mul]
  rcases hW _ _ hT with h | h
  · rcases hW _ _ h with h | h
    · rcases hW _ _ h with h | h
      · have := h w1 hw1
        rw [← hF w1 hD1] at this
        exact mul_ne_zero hf1 (pow_ne_zero _ hD1) this
      · have := h w2 hw2
        rw [← hG w2 hD2] at this
        exact mul_ne_zero hg2 (pow_ne_zero _ hD2) this
    · exact hD1 (h w1 hw1)
  · exact hD2 (h w2 hw2)

end

end DenseAlg

end WGA

end UnionCorr
