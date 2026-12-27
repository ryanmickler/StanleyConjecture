import StanleyConj.HookRibbonMixedCharacters

/-!
# Nonnegative exponents for a family of torus directions

In the matrix presentation of a hook input, let `D i = X_i / Y_i` and
`C i = Y_i / X_{i+1}`. For each symmetry direction write `δ` for the exponent of
`β`. The four oriented characters at a diagonal and a neighbouring pair are `D i`,
`D i / β`, `C i` and `β * C i`. The chamber condition says their exponents are
nonnegative. See `bdd_hook_circular.md`, §2, at `52e4bc7` for the matrix
characters and `HookRibbonUniversal` for the ratios of consecutive nodes.

We lift the exponent of `β` to the positive and negative parts of `δ` on the two
plane variables. The remaining exponents on spans and gaps are nonnegative by
the chamber condition. This construction works simultaneously on an arbitrary
finite set of directions, including the two physical axes. A direction with
`δ = 0` changes only the spans and gaps. All results concern the matrix
characters and apply independently of how a torus action was constructed.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open MvPolynomial Finsupp

variable {σ : Type} {p : ℕ}

/-- The field in which the independent torus characters are evaluated. -/
abbrev Rat (σ : Type) := FractionRing (MvPolynomial σ ℚ)

/-- The character associated to a coordinate of the torus. -/
def indet (i : σ) : Rat σ := algebraMap (MvPolynomial σ ℚ) (Rat σ) (X i)

/-- The monomial with exponent vector `e` as an element of the rational function field. -/
def character (e : σ →₀ ℕ) : Rat σ :=
  algebraMap (MvPolynomial σ ℚ) (Rat σ) (monomial e 1)

/-- Character evaluation as a product of powers of the independent variables. -/
theorem character_eq (e : σ →₀ ℕ) :
    character e = e.prod fun i n => indet i ^ n := by
  rw [character, ← prod_X_pow_eq_monomial]
  simp only [Finsupp.prod, indet, map_prod, map_pow]

/-- A character with a nonnegative exponent vector is a monomial. -/
theorem character_monomial (e : σ →₀ ℕ) : IsMonomial indet (character e) :=
  ⟨e, character_eq e⟩

/-- Distinct exponent vectors give distinct monomials in the rational function field. -/
theorem character_injective : Function.Injective (character (σ := σ)) := by
  intro e f he
  exact monomial_left_injective (one_ne_zero : (1 : ℚ) ≠ 0)
    (IsFractionRing.injective (MvPolynomial σ ℚ) (Rat σ) he)

/-- A torus character is nonzero. -/
theorem character_ne_zero (e : σ →₀ ℕ) : character e ≠ 0 := by
  intro he
  have hz : (monomial e 1 : MvPolynomial σ ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial σ ℚ) (Rat σ) (he.trans (map_zero _).symm)
  simp at hz

/-- The zero exponent gives the trivial character. -/
@[simp] theorem character_zero : character (0 : σ →₀ ℕ) = 1 := by
  simp [character_eq]

/-- Addition of exponent vectors corresponds to multiplication. -/
theorem character_add (e f : σ →₀ ℕ) :
    character (e + f) = character e * character f := by
  simp only [character, ← map_mul, monomial_mul_monomial, one_mul]

/-- Repeated addition in the character lattice corresponds to raising to a power. -/
theorem character_nsmul (n : ℕ) (e : σ →₀ ℕ) :
    character (n • e) = character e ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, character_add, ih, pow_succ]

/-- Evaluate a monomial in the hook variables after monomial substitution. -/
theorem mono_character (E : HookVar p → σ →₀ ℕ) (m : HookVar p →₀ ℕ) :
    mono (fun v => character (E v)) m = character (∑ v, m v • E v) := by
  rw [mono_eq_prod]
  induction (Finset.univ : Finset (HookVar p)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, character_add, character_nsmul, ih]

/-- A positive exponent at a specified axis cannot disappear in a sum of
nonnegative exponents. -/
theorem sum_exponent_ne_zero (E : HookVar p → σ →₀ ℕ) (m : HookVar p →₀ ℕ)
    {v : HookVar p} (hm : m v ≠ 0) {i : σ} (hv : E v i ≠ 0) :
    (∑ w, m w • E w) ≠ 0 := by
  intro h
  have hi := DFunLike.congr_fun h i
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hi
  exact (mul_ne_zero hm hv) ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    hi v (Finset.mem_univ _))

/-- Distinct plane characters of positive degree give admissible values, even
when the spans and gaps satisfy relations. -/
theorem admissible_characters (E : HookVar p → σ →₀ ℕ)
    (hqt : E .q ≠ E .t) (hq : ∃ i, E .q i ≠ 0) (ht : ∃ i, E .t i ≠ 0) :
    Admissible (fun v => character (E v)) where
  ne_zero _ := character_ne_zero _
  q_ne_t := character_injective.ne hqt
  mono_ne_one m hm := by
    rw [mono_character, ← character_zero (σ := σ)]
    apply character_injective.ne
    rcases hm with hm | hm
    · obtain ⟨i, hi⟩ := hq
      exact sum_exponent_ne_zero E m hm hi
    · obtain ⟨i, hi⟩ := ht
      exact sum_exponent_ne_zero E m hm hi

/-- A list of torus directions on the matrix characters. The diagonal and gap
exponents are nonnegative. The other two oriented weights give the bounds on `δ`.
The two independent plane axes have opposite signs for the exponent of `β`.
The last gap has no geometric role. -/
structure Chamber (σ : Type) (p : ℕ) where
  /-- Exponents of the character `β` of the symplectic form. -/
  delta : σ →₀ ℤ
  /-- Exponents of the oriented characters `X_i / Y_i`. -/
  diag : Fin p → σ →₀ ℕ
  /-- Exponents of the oriented characters `Y_i / X_{i+1}` for successive nodes. -/
  gap : Fin p → σ →₀ ℕ
  /-- The oriented character `X_i / (β Y_i)` has nonnegative exponents. -/
  diag_bound : ∀ i j, delta j ≤ diag i j
  /-- The oriented character `β Y_i / X_{i+1}` has nonnegative exponents. -/
  gap_bound : ∀ i : Fin p, i.val + 1 < p → ∀ j, -delta j ≤ gap i j
  /-- The first plane component occurs among the directions. -/
  pos : ∃ i, 0 < delta i
  /-- The second plane component occurs among the directions. -/
  neg : ∃ i, delta i < 0

namespace Chamber

variable (c : Chamber σ p)

/-- Choose the nonnegative part of `δ` for `q` and the nonnegative part of `-δ`
for `t`. The spans and gaps receive the remaining degrees. -/
def exponent : HookVar p → σ →₀ ℕ
  | .q => c.delta.mapRange Int.toNat rfl
  | .t => c.delta.mapRange (fun n => (-n).toNat) rfl
  | .span i => c.diag i - c.delta.mapRange Int.toNat rfl
  | .gap i => c.gap i - c.delta.mapRange (fun n => (-n).toNat) rfl

/-- The difference of the two plane exponents recovers `δ` in every direction. -/
theorem exponent_sub (j : σ) :
    (c.exponent .q j : ℤ) - c.exponent .t j = c.delta j := by
  simp only [exponent, mapRange_apply]
  omega

/-- The chosen lift recovers the entire diagonal weight. -/
theorem exponent_diag (i : Fin p) :
    c.exponent .q + c.exponent (.span i) = c.diag i := by
  apply add_tsub_cancel_of_le
  intro j
  simpa [exponent] using c.diag_bound i j

/-- The chosen lift recovers each actual gap weight. -/
theorem exponent_gap (i : Fin p) (hi : i.val + 1 < p) :
    c.exponent .t + c.exponent (.gap i) = c.gap i := by
  apply add_tsub_cancel_of_le
  intro j
  simpa [exponent] using c.gap_bound i hi j

/-- Values of the hook variables at the lifted characters. -/
def values (v : HookVar p) : Rat σ := character (c.exponent v)

/-- The lifted values meet all denominator conditions of the universal expansion. -/
theorem admissible : Admissible c.values := by
  obtain ⟨i, hi⟩ := c.pos
  obtain ⟨j, hj⟩ := c.neg
  apply admissible_characters
  · intro h
    have h' := c.exponent_sub i
    rw [h] at h'
    omega
  · exact ⟨i, by simp only [exponent, mapRange_apply]; omega⟩
  · exact ⟨j, by simp only [exponent, mapRange_apply]; omega⟩

end Chamber

end SymFun.HookRibbon.Characters
