import StanleyConj.SmoothHornChart

/-!
# Interpolation in the moving output chart for Geometric KTT

**Source.** `notes/stanley_8_5/smoothness_and_8_5.md`, §1, Lemma 1, proof of
detection on the separated graph and base change.
This is the interpolation step used for the column motions in
`notes/geometric_ktt/horn_separation.md`, §3, (4).

We expand a polynomial in ordered slots in the tensor of the output cell bases.
Each coefficient is a polynomial on the ambient chart. The separated point
tests and `GraphDensity` place these coefficients in the union ideal. The
expansion therefore vanishes after any specialization through that ideal
whose slots satisfy the output normal forms, including over nonreduced rings.
-/

open MvPolynomial Finset

namespace UnionCorr.KTT

open WGA StanleySmooth.Horn

variable {μ ν lam : YoungDiagram}

/-- A polynomial in the abscissas and ordinates of the slots is a sum of
monomials with one exponent vector for each list of variables. -/
private theorem slots_induction {R : Type*} [CommRing R] {k : ℕ} (u : Slots k R)
    {P : Slots k R → Prop}
    (mono : ∀ (d e : Fin k →₀ ℕ) (a : R), P (monomial d (monomial e a)))
    (add : ∀ v w, P v → P w → P (v + w)) : P u := by
  induction u using MvPolynomial.induction_on' with
  | add v w hv hw => exact add v w hv hw
  | monomial d v =>
    induction v using MvPolynomial.induction_on' with
    | add v w hv hw => rw [map_add]; exact add _ _ hv hw
    | monomial e a => exact mono d e a

/-- A slot polynomial admits coefficients in the chart ring indexed by ordered
tuples of cells. On an interpolating configuration each is a weighted sum of
point tests. The same coefficients reconstruct the value in any target ring
where the slots satisfy the output normal forms. -/
theorem exists_output_expansion {R : Type*} [CommRing R] {k : ℕ}
    (z : ChartVar lam → R) (u : Slots k R) :
    ∃ a : (Fin k → Cell lam) → R,
      (∀ c (p : Configuration lam R) W, Interpolates z p W →
        p.base (a c) = ∑ j : Fin k → Cell lam, (∏ i, W (c i) (j i)) * (p.tuple j).value u) ∧
      ∀ {A : Type*} [CommRing A] (ψ : R →+* A) (x y : Fin k → A),
        (∀ (j : Fin k) (r b : ℕ), x j ^ b * y j ^ r =
          ∑ i : Cell lam, (x j ^ i.val.2 * y j ^ i.val.1) * ψ (piCol lam z (r, b) i)) →
        eval₂Hom (eval₂Hom ψ y) x u = ∑ c : Fin k → Cell lam,
          ψ (a c) * ∏ j, (x j ^ (c j).val.2 * y j ^ (c j).val.1) := by
  induction u using slots_induction with
  | add v w hv hw =>
    obtain ⟨a, ha, ea⟩ := hv
    obtain ⟨b, hb, eb⟩ := hw
    refine ⟨fun c => a c + b c, ?_, ?_⟩
    · intro c p W hW
      simp only [map_add, ha c p W hW, hb c p W hW, mul_add, sum_add_distrib]
    · intro A _ ψ x y hxy
      simp only [map_add, ea ψ x y hxy, eb ψ x y hxy, add_mul, sum_add_distrib]
  | mono d e a =>
    refine ⟨fun c => a * ∏ i, piCol lam z (e i, d i) (c i),
      fun c p W hW => interpolate_monomial z p W hW c d e a, ?_⟩
    intro A _ ψ x y hxy
    have hp : (∏ j, (x j ^ d j * y j ^ e j)) =
        ∏ j, ∑ i : Cell lam, (x j ^ i.val.2 * y j ^ i.val.1) *
          ψ (piCol lam z (e j, d j) i) :=
      prod_congr rfl fun j _ => hxy j (e j) (d j)
    rw [eval₂Hom_monomial, eval₂Hom_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      mul_comm (∏ j, y j ^ e j), ← prod_mul_distrib, hp, Fintype.prod_sum, Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [prod_mul_distrib, map_mul, map_prod]
    ac_rfl

/-- Assume the graph density property and a nonempty output. Let a polynomial
in `k` slots vanish on every ordered `k`-tuple of points of every separated
configuration of the disjoint graph. Specialize the chart ring by a map to `S`
that kills the union ideal, and then map `S` to `A`. The polynomial vanishes at
any slot values in `A` that satisfy the normal forms of the specialized output.
The specialized output need not be the monomial ideal. -/
theorem detects_of_output (hd : GraphDensity μ ν lam) {S A : Type*} [CommRing S] [CommRing A]
    (φ : Ambient μ ν lam →+* S) (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ)
    (hlam : (0, 0) ∈ lam.cells) (ι : S →+* A) {k : ℕ} (x y : Fin k → A)
    (hxy : ∀ (j : Fin k) (a b : ℕ), x j ^ b * y j ^ a =
      ∑ i : Cell lam, (x j ^ i.val.2 * y j ^ i.val.1) *
        ι (piCol lam (φ ∘ output μ ν lam) (a, b) i))
    (u : Slots k (Ambient μ ν lam))
    (hu : ∀ p ∈ tuples k (configurations μ ν lam), p.value u = 0) :
    MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (ι.comp φ) y) x u = 0 := by
  obtain ⟨a, ha, he⟩ := exists_output_expansion (output μ ν lam) u
  rw [he (ι.comp φ) x y (by
    intro j r b
    simpa only [← ChartNum.comp_piCol, Function.comp_apply, RingHom.comp_apply] using hxy j r b)]
  refine sum_eq_zero fun c _ => ?_
  suffices hc : φ (a c) = 0 by rw [RingHom.comp_apply, hc, map_zero, zero_mul]
  apply RingHom.mem_ker.mp
  apply hφ
  apply hd
  intro z hz P hP
  let p : Configuration lam (Ambient μ ν lam) := ⟨eval z, P⟩
  have h3 : p.base ∘ output μ ν lam = comp3 z := by
    funext i
    exact eval_X _
  have hW := interpolates_of_points (output μ ν lam) p (by rw [h3]; exact hz.2.2.1)
    hlam (by rw [h3]; exact hP.2.2.1) hP.2.2.2
  change p.base (a c) = 0
  rw [ha c p _ hW]
  refine sum_eq_zero fun j _ => ?_
  rw [hu (p.tuple j) ⟨p, ⟨z, hz, rfl, hP⟩, j, rfl⟩, mul_zero]

end UnionCorr.KTT
