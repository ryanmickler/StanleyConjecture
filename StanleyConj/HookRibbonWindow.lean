import StanleyConj.BddNonneg

/-!
# The active factor of the Macdonald coefficient with a hook input

Let `μ = (r+1, 1^l)` be a hook and `T = (μ, ν; λ)`. Codex's written proof of
Ben Dali–D'Adderio Conjecture 3 for every hook input factors the Macdonald coefficient
`G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` into `2N - p² - 1` binomials `q^u t^v - 1` and an
*active factor* `P_{p,a}`. Here `p` is the number of edge-connected components of `λ/ν`,
which are ribbons, and `a` is the number of occupied rows of `λ/ν` minus `l + 1`.
The active factor depends only on `p`, `a` and the ratios of `2p` nodes `X_b, Y_b`, the first
and last nodes of the components. Its adjacent ratios are

`X_b / Y_b = q · q^{width_b - 1} t^{height_b - 1}`,
`Y_b / X_{b+1} = t · q^{(deleted columns)} t^{(deleted rows)}`.

With `β := q/t`, `g(v) := (1 - β v)/(1 - v)` and `ω(v) := (1 - v/β)/(1 - v)`, Codex writes

`χ_d := β^{binom d 2} Σ_{|I| = d} ∏_{i ∈ I, j ∉ I} g(X_i/X_j) ∏_{i ∈ I, j} ω(X_i/Y_j)`,
`D := ∏_b X_b/(β Y_b)`,
`U := ∏_{i ≤ j} (X_i/Y_j - 1) ∏_{i > j} (Y_j/X_i - 1)`,
`P_{p,a} := U Σ_{d=0}^{a} (-1)^{a-d} (β^d D - 1) χ_d`.

Here `activeFactor` uses the orientation `1 - x` of `SymFun.macUpper`, so that
`activeFactor p a = (-1)^{p²+1} P_{p,a}`. The normalized window statement
`ActiveWindow p a` asks that `activeFactor p a / (1-t)^{p²+1}` lie in `ℕ[α,γ]` at every
physical choice of nodes. Codex's proof obtains this for every `a < p` from a squarefree
Cohen–Macaulay degeneration of the variety of circular complexes. We prove the case
`a = 0` (`activeWindow_zero`), where the active factor is a product of `p² + 1`
binomials.

**Source.** Codex, `bdd_hook_ribbons.md`, §3, Factorization (2), and §4, at `52e4bc7`
(13 December 2026), unpublished and ours.
The definitions follow that section with the orientation change stated above.
-/

open MvPolynomial

noncomputable section

namespace SymFun.HookRibbon

section Field

variable {F : Type*} [Field F]

/-- The factor `g(v) = (1 - β v)/(1 - v)` of the subset expansion. -/
def gFac (β v : F) : F := (1 - β * v) / (1 - v)

/-- The factor `ω(v) = (1 - v/β)/(1 - v)` of the subset expansion. -/
def omegaFac (β v : F) : F := (1 - v / β) / (1 - v)

/-- **The subset sum** `χ_d = β^{binom d 2} Σ_{|I| = d} ∏_{i ∈ I, j ∉ I} g(X_i/X_j)
∏_{i ∈ I, j} ω(X_i/Y_j)` of Codex's ribbon factorization, at values in a field. -/
def chi (p : ℕ) (β : F) (X Y : Fin p → F) (d : ℕ) : F :=
  β ^ d.choose 2 * ∑ I ∈ (Finset.univ : Finset (Fin p)).powersetCard d,
    (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, gFac β (X i / X j)) *
      ∏ i ∈ I, ∏ j : Fin p, omegaFac β (X i / Y j)

/-- **The unit factor** `∏_{i ≤ j} (1 - X_i/Y_j) ∏_{i > j} (1 - Y_j/X_i)`, the product of
`p²` binomials. It is `(-1)^{p²}` times Codex's `U`. -/
def unitFactor (p : ℕ) (X Y : Fin p → F) : F :=
  ∏ c : Fin p × Fin p, if c.1 ≤ c.2 then 1 - X c.1 / Y c.2 else 1 - Y c.2 / X c.1

/-- The node product `D = ∏_b X_b/(β Y_b)`. -/
def nodeProd (p : ℕ) (β : F) (X Y : Fin p → F) : F :=
  ∏ b : Fin p, X b / (β * Y b)

/-- **The active factor** `U Σ_{d=0}^{a} (-1)^{a-d} (1 - β^d D) χ_d`, with the unit factor of
`unitFactor`. It equals `(-1)^{p²+1} P_{p,a}` for Codex's `P_{p,a}` (`bdd_hook_ribbons.md`,
§3, (2), at `52e4bc7`). -/
def activeFactor (p a : ℕ) (β : F) (X Y : Fin p → F) : F :=
  unitFactor p X Y * ∑ d ∈ Finset.range (a + 1),
    (-1) ^ (a - d) * (1 - β ^ d * nodeProd p β X Y) * chi p β X Y d

/-- The empty subset gives `χ_0 = 1`. -/
@[simp]
theorem chi_zero (p : ℕ) (β : F) (X Y : Fin p → F) : chi p β X Y 0 = 1 := by
  simp [chi]

/-- At `a = 0` the active factor is the unit factor times `1 - D`. -/
theorem activeFactor_zero (p : ℕ) (β : F) (X Y : Fin p → F) :
    activeFactor p 0 β X Y = unitFactor p X Y * (1 - nodeProd p β X Y) := by
  simp [activeFactor]

end Field

/-! ### Physical nodes -/

/-- A monomial `q^u t^v` with natural exponents. -/
def IsMono (x : QQt) : Prop := ∃ u v : ℕ, x = macQ ^ u * macT ^ v

namespace IsMono

/-- The monomial `1`. -/
theorem one : IsMono 1 := ⟨0, 0, by simp⟩

/-- A product of monomials is a monomial. -/
theorem mul {x y : QQt} (hx : IsMono x) (hy : IsMono y) : IsMono (x * y) := by
  obtain ⟨u, v, rfl⟩ := hx
  obtain ⟨u', v', rfl⟩ := hy
  exact ⟨u + u', v + v', by ring⟩

/-- The parameter `q` is a monomial. -/
theorem q : IsMono macQ := ⟨1, 0, by simp⟩

/-- The parameter `t` is a monomial. -/
theorem t : IsMono macT := ⟨0, 1, by simp⟩

/-- A monomial is nonzero. -/
theorem ne_zero {x : QQt} (hx : IsMono x) : x ≠ 0 := by
  obtain ⟨u, v, rfl⟩ := hx
  exact mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)

/-- A finite product of monomials is a monomial. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → QQt} (h : ∀ i ∈ s, IsMono (f i)) :
    IsMono (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsMono (fun _ _ => mul) one h

end IsMono

/-- For a monomial `x = q^u t^v`, the normalized binomial `(1 - x)/(1 - t)` lies in `ℕ[α,γ]`. -/
theorem bddNonneg_one_sub_of_isMono {x : QQt} (hx : IsMono x) :
    BddNonneg ((1 - x) / (1 - macT)) := by
  obtain ⟨u, v, rfl⟩ := hx
  exact BddNonneg.binomial u v

/-- **Physical nodes.** The adjacent ratios have the form `X_b / Y_b = q · (monomial)` and
`Y_b / X_{b+1} = t · (monomial)`. For the first and last nodes of the ribbon components of `λ/ν`
the monomials are `q^{width_b - 1} t^{height_b - 1}` and `q^{c_b} t^{r_b}`, with `c_b, r_b` the
numbers of columns and rows of `λ` deleted in the gap after component `b` (Codex,
`bdd_hook_ribbons.md`, §3, at `52e4bc7`). Codex's proof allows independent monomials, as here. -/
def PhysicalNodes (p : ℕ) (X Y : Fin p → QQt) : Prop :=
  (∀ b : Fin p, IsMono (X b / (macQ * Y b))) ∧
    ∀ b c : Fin p, c.val = b.val + 1 → IsMono (Y b / (macT * X c))

namespace PhysicalNodes

variable {p : ℕ} {X Y : Fin p → QQt}

/-- Physical nodes are nonzero. -/
theorem X_ne_zero (h : PhysicalNodes p X Y) (b : Fin p) : X b ≠ 0 :=
  (div_ne_zero_iff.mp (h.1 b).ne_zero).1

/-- Physical nodes are nonzero. -/
theorem Y_ne_zero (h : PhysicalNodes p X Y) (b : Fin p) : Y b ≠ 0 :=
  right_ne_zero_of_mul (div_ne_zero_iff.mp (h.1 b).ne_zero).2

/-- For `i ≤ j`, the ratio `X_i / Y_j` is `q` times a monomial. It is the product of the
adjacent ratios from `X_i` to `Y_j`. -/
theorem isMono_X_div_qY (h : PhysicalNodes p X Y) {i j : Fin p} (hij : i ≤ j) :
    IsMono (X i / (macQ * Y j)) := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  induction d generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this
    exact h.1 j
  | succ d ih =>
    let j' : Fin p := ⟨i.val + d, by omega⟩
    have hj' : IsMono (X i / (macQ * Y j')) := ih (Fin.mk_le_mk.mpr (by omega)) rfl
    have hstep : IsMono (Y j' / (macT * X j)) := h.2 j' j (by simp [j']; omega)
    have hcomp : IsMono (X j / (macQ * Y j)) := h.1 j
    have hY' := h.Y_ne_zero j'
    have hX := h.X_ne_zero j
    have hY := h.Y_ne_zero j
    have hq := macQ_ne_zero
    have ht := macT_ne_zero
    have heq : X i / (macQ * Y j) =
        X i / (macQ * Y j') * (Y j' / (macT * X j)) * (X j / (macQ * Y j)) *
          (macQ * macT) := by
      field_simp
    rw [heq]
    exact ((hj'.mul hstep).mul hcomp).mul (IsMono.q.mul IsMono.t)

/-- For `j < i`, the ratio `Y_j / X_i` is `t` times a monomial. -/
theorem isMono_Y_div_tX (h : PhysicalNodes p X Y) {i j : Fin p} (hji : j < i) :
    IsMono (Y j / (macT * X i)) := by
  obtain ⟨d, hd⟩ : ∃ d, i.val = j.val + 1 + d := ⟨i.val - j.val - 1, by omega⟩
  induction d generalizing i with
  | zero => exact h.2 j i (by omega)
  | succ d ih =>
    let i' : Fin p := ⟨j.val + 1 + d, by omega⟩
    have hi' : IsMono (Y j / (macT * X i')) := ih (Fin.mk_lt_mk.mpr (by omega)) rfl
    have hcomp : IsMono (X i' / (macQ * Y i')) := h.1 i'
    have hstep : IsMono (Y i' / (macT * X i)) := h.2 i' i (by simp [i']; omega)
    have hX' := h.X_ne_zero i'
    have hY' := h.Y_ne_zero i'
    have hX := h.X_ne_zero i
    have hq := macQ_ne_zero
    have ht := macT_ne_zero
    have heq : Y j / (macT * X i) =
        Y j / (macT * X i') * (X i' / (macQ * Y i')) * (Y i' / (macT * X i)) *
          (macQ * macT) := by
      field_simp
    rw [heq]
    exact ((hi'.mul hcomp).mul hstep).mul (IsMono.q.mul IsMono.t)

/-- For `i ≤ j`, the ratio `X_i / Y_j` is a monomial. -/
theorem isMono_X_div_Y (h : PhysicalNodes p X Y) {i j : Fin p} (hij : i ≤ j) :
    IsMono (X i / Y j) := by
  have heq : X i / Y j = macQ * (X i / (macQ * Y j)) := by
    have := macQ_ne_zero
    field_simp
  rw [heq]
  exact IsMono.q.mul (h.isMono_X_div_qY hij)

/-- For `j < i`, the ratio `Y_j / X_i` is a monomial. -/
theorem isMono_Y_div_X (h : PhysicalNodes p X Y) {i j : Fin p} (hji : j < i) :
    IsMono (Y j / X i) := by
  have heq : Y j / X i = macT * (Y j / (macT * X i)) := by
    have := macT_ne_zero
    field_simp
  rw [heq]
  exact IsMono.t.mul (h.isMono_Y_div_tX hji)

/-- With `β = q/t`, the node product `D = ∏_b X_b/(β Y_b) = ∏_b t (X_b/(q Y_b))` is a
monomial. -/
theorem isMono_nodeProd (h : PhysicalNodes p X Y) :
    IsMono (nodeProd p (macQ / macT) X Y) := by
  apply IsMono.prod
  intro b _
  have heq : X b / (macQ / macT * Y b) = macT * (X b / (macQ * Y b)) := by
    have := macQ_ne_zero
    have := macT_ne_zero
    have := h.Y_ne_zero b
    field_simp
  rw [heq]
  exact IsMono.t.mul (h.1 b)

end PhysicalNodes

/-! ### The normalized window -/

/-- **The normalized active window.** At every physical choice of nodes,
`activeFactor p a / (1-t)^{p²+1}` lies in `ℕ[α,γ]` with `α = (1-q)/(1-t)` and `γ = t-1`.
Codex's written proof of Ben Dali–D'Adderio Conjecture 3 for hook inputs proves this for every
`a < p` (`bdd_circular_chains.md`, Theorem 2, with `bdd_circular_positroids.md`, Theorem 8, at
`52e4bc7`; ours and unpublished). Lean proves the statement for `a ≤ 1`. The Lean proof of
Conjecture 3 for hook inputs (`HookRibbonPhysical`) does not use it. -/
def ActiveWindow (p a : ℕ) : Prop :=
  ∀ X Y : Fin p → QQt, PhysicalNodes p X Y →
    BddNonneg (activeFactor p a (macQ / macT) X Y / (1 - macT) ^ (p ^ 2 + 1))

/-- **The window at `a = 0`.** The active factor is `U (1 - D)`, a product of `p² + 1`
binomials `1 - q^u t^v` with natural exponents, by the physical adjacent ratios. Each one
divided by `1 - t` lies in `ℕ[α,γ]`. This is Codex's case `a = 0` of
`bdd_hook_ribbons.md`, §4, at `52e4bc7`. -/
theorem activeWindow_zero (p : ℕ) : ActiveWindow p 0 := by
  intro X Y hXY
  rw [activeFactor_zero]
  have hcard : (Finset.univ : Finset (Fin p × Fin p)).card = p ^ 2 := by
    simp [sq]
  have hU : BddNonneg (unitFactor p X Y / (1 - macT) ^ (p ^ 2)) := by
    rw [← hcard]
    unfold unitFactor
    apply BddNonneg.normalized_prod
    rintro ⟨i, j⟩ -
    dsimp only
    split_ifs with hij
    · exact bddNonneg_one_sub_of_isMono (hXY.isMono_X_div_Y hij)
    · exact bddNonneg_one_sub_of_isMono (hXY.isMono_Y_div_X (lt_of_not_ge hij))
  have hD : BddNonneg ((1 - nodeProd p (macQ / macT) X Y) / (1 - macT) ^ 1) := by
    rw [pow_one]
    exact bddNonneg_one_sub_of_isMono hXY.isMono_nodeProd
  exact BddNonneg.normalized_mul hU hD

end SymFun.HookRibbon
