import StanleyConj.HoneycombLocal

/-!
# The two-center correction by Bézout's identity

The local factors in §3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md` (6d4d077)
are the two coefficients in a single polynomial identity.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Etale ChartBasis Isospectral MvPolynomial
variable {α β ρ : YoungDiagram} {T A B : Triple}
variable {n a l i j r : ℕ} {u : Rows ℂ n}

open scoped Polynomial

/-- Before translating the right child, express the desired polynomial
in its local coordinate. Translation then recovers the original polynomial. -/
theorem shift_horizontal (P : Polynomial ℂ) :
    shift D (horizontal D (P.comp (Polynomial.X + 1))) = horizontal D P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp,map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp]
    have hc : shift D (horizontal D (Polynomial.C a)) = horizontal D (Polynomial.C a) := by
      rw [horizontal,Polynomial.aeval_C,IsScalarTower.algebraMap_apply ℂ D (PlaneOver D)]
      exact (shift D).commutes _
    simp only [map_mul,map_pow,map_add,map_one,horizontal_X,hc,shift_x,sub_add_cancel]

/-- A scalar first-order correction is unchanged by horizontal translation. -/
@[simp] theorem shift_eps (c : ℂ) : shift D (eps c) = eps c := (shift D).commutes _

/-- Multiplying a local relation by a corrected complementary factor
produces the global relation. The quadratic error vanishes over dual
numbers, and the two linear terms combine by the Bézout identity. -/
theorem combine_factor {p q : ℕ} {c : ℂ} {x z S R : PlaneOver D}
    {I : Ideal (PlaneOver D)} (hp : c ≠ 0 → i ≤ p) (hq : c ≠ 0 → j ≤ q)
    (h : S * z^j + R * x^i = 1)
    (he : x^p * X 1 ^ r - eps c * (x^(p-i) * X 1 ^ (r+l)) * S ∈ I) :
    x^p * z^q * X 1 ^ r - eps c * (x^(p-i) * z^(q-j)) * X 1 ^ (r+l) ∈ I := by
  by_cases hc : c = 0
  · simp only [hc,eps_zero,zero_mul,sub_zero] at he ⊢
    rw [mul_right_comm]
    exact I.mul_mem_right _ he
  have hh := I.mul_mem_right (z^q - eps c * z^(q-j) * X 1 ^ l * R) he
  have h₁ : x^p = x^(p-i) * x^i := by rw [← pow_add,Nat.sub_add_cancel (hp hc)]
  have h₂ : z^q = z^(q-j) * z^j := by rw [← pow_add,Nat.sub_add_cancel (hq hc)]
  convert hh using 1
  rw [h₁,h₂,pow_add (X 1 : PlaneOver D) r l]
  linear_combination
    eps c * x^(p-i) * z^(q-j) * X 1 ^ r * X 1 ^ l * h -
    x^(p-i) * z^(q-j) * X 1 ^ r * (X 1 ^ l)^2 * S * R * eps_eps c c

/-- The first-order row relation on the parent before taking normal
forms. We keep all rows, even those with a nonstandard correction. -/
def RawRow (I : Ideal (PlaneOver D)) (r l : ℕ) (P Q : Polynomial ℂ) (c : ℂ) : Prop :=
  horizontal D P * X 1 ^ r - eps c * horizontal D Q * X 1 ^ (r+l) ∈ I

/-- The two local corrections give the claimed row polynomial and
its first-order change in the intersection ideal. -/
theorem raw_intersection {p q : ℕ} {c : ℂ} {S R : Polynomial ℂ}
    {I J : Ideal (PlaneOver D)} (hp : c ≠ 0 → i ≤ p) (hq : c ≠ 0 → j ≤ q)
    (h : S * (Polynomial.X - 1)^j + R * Polynomial.X^i = 1)
    (he : cellMono (r,p) - eps c * cellMono (r+l,p-i) * horizontal D S ∈ I)
    (hf : cellMono (r,q) - eps c * cellMono (r+l,q-j) *
      horizontal D (R.comp (Polynomial.X+1)) ∈ J) :
    RawRow (I ⊓ shifted J) r l (rowPoly p q) (rowPoly (p-i) (q-j)) c := by
  have hh := congrArg (horizontal D) h
  simp only [map_mul,map_add,map_sub,map_pow,map_one,horizontal_X] at hh
  simp only [RawRow,rowPoly,map_mul,map_sub,map_pow,map_one,horizontal_X]
  apply Ideal.mem_inf.mpr
  refine ⟨combine_factor hp hq hh he,?_⟩
  have ht : shift D (cellMono (r,q) - eps c * cellMono (r+l,q-j) *
      horizontal D (R.comp (Polynomial.X+1))) ∈ shifted J := Ideal.mem_map_of_mem _ hf
  simp only [cellMono,map_sub,map_mul,map_pow,shift_x,shift_y,shift_eps,shift_horizontal] at ht
  rw [mul_comm (X 0 ^ p),mul_comm (X 0 ^ (p-i))]
  rw [add_comm] at hh
  exact combine_factor hq hp hh ht

/-- Every horizontal split with the same row vector available through
the two given weights admits simultaneous corrected row relations on
a dual number point of the reduced parent union. -/
theorem simultaneous_rows (fit : T.Fits n) (cut : Split T A B) (ha : A.One) (hb : B.One)
    (hx : ∀ k ≤ i, Realized A l u k) (hy : ∀ k ≤ j, Realized B l u k) :
    ∃ p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam),
      ∃ t ∈ tanAt (unionIdeal T.μ T.ν T.lam) p,
        ∀ s r, RawRow (pointIdeal (T.part s) (infinitesimal (side T p s) (side T t s)))
          r l (rowPoly (A.d s r) (B.d s r)) (rowPoly (A.d s r-i) (B.d s r-j)) (padded u s r) := by
  have hf (s : Fin 3) (r : ℕ) (hr : n ≤ r) : A.d s r = 0 ∧ B.d s r = 0 := by
    apply Nat.add_eq_zero_iff.mp
    rw [← cut.widths]
    exact (fit s r hr).1
  obtain ⟨R,S,h⟩ := row_coprime i j
  rw [add_comm] at h
  obtain ⟨v,hv⟩ := local_polynomial ha (fun s r hr => (hf s r hr).1) hx S
  obtain ⟨w,hw⟩ := local_polynomial hb (fun s r hr => (hf s r hr).2) hy
    (R.comp (Polynomial.X+1))
  obtain ⟨p,hp,t,ht,he⟩ := separate_tangents fit cut ha hb hv.tangent_mem hw.tangent_mem
  refine ⟨p,hp,t,ht,fun s r => ?_⟩
  rw [he]
  exact raw_intersection (padded_width (hx _ le_rfl) s r) (padded_width (hy _ le_rfl) s r)
    h (hv.equation ha s r) (hw.equation hb s r)

end UnionCorr.StanleySmooth.Honeycomb
end
