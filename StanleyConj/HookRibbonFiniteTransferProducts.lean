import StanleyConj.HookRibbonFiniteTransferQuotient

/-!
# Products in a common parameter algebra

Codex, *Finite transfer for the circular initial ideal*, unpublished
`hook-transfer/progress.md` at `bbcaac4`, §3. This interface
distinguishes a cutoff on the whole column from one on its parameter
exponent alone. The quotient is presented by an algebra homomorphism.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset MvPolynomial

variable {E K B ι κ : Type} [Field K] [CommRing B] [Algebra K B]
  [Fintype E] {d n b : ℕ}

/-- Multiplication in the common algebra by the image of a power product
of the linear parameters. -/
def action (q : MvPolynomial E K →ₐ[K] B) (A : Matrix (Fin d) E K)
    (α : Fin d →₀ ℕ) : B →ₗ[K] B :=
  LinearMap.mul K B (q (formPower A α))

/-- Successive products correspond to addition of parameter exponents. -/
theorem action_add (q : MvPolynomial E K →ₐ[K] B) (A : Matrix (Fin d) E K)
    (α β : Fin d →₀ ℕ) (x : B) :
    action q A α (action q A β x) = action q A (α+β) x := by
  have hm : monomial (α+β) (1 : K) = monomial α 1 * monomial β 1 := by
    rw [monomial_mul_monomial,one_mul]
  simp only [action,LinearMap.mul_apply',formPower,hm,map_mul,mul_assoc]

/-- Product columns become the orbit of their generating monomial under
the parameter action. -/
theorem action_monomial (q : MvPolynomial E K →ₐ[K] B) (A : Matrix (Fin d) E K)
    (u : E →₀ ℕ) (α : Fin d →₀ ℕ) :
    action q A α (q (monomial u 1)) = q (parameterProduct A u α) := by
  rw [action,LinearMap.mul_apply',parameterProduct,map_mul,mul_comm]

/-- Column labels for the shifted parameter products at cutoff `n`. The
inequality is additive, including when the shift is above the cutoff.
This agrees definitionally with the indexing of
`Shelling.ParameterColumn` for restriction sizes. -/
abbrev ProductIndex (r : ι → ℕ) (d n : ℕ) :=
  Σ i : ι, ↥((degreeBall (Fin d) n).filter fun α => α.degree + r i ≤ n)

/-- The shift and the parameter exponent of an indexed product fit
together in the selected cutoff. -/
theorem productIndex_bound {r : ι → ℕ} (j : ProductIndex r d n) :
    r j.1 + j.2.val.degree ≤ n :=
  (Nat.add_comm _ _).trans_le (mem_filter.mp j.2.property).2

variable [DecidableEq E] [Fintype ι] {Δ : Finset (Finset E)}
  {m : MonomialOrder.{0,0} E} {s : ι → E →₀ ℕ} {r : ι → ℕ}

/-- The face-row basis hypothesis for all products in a shifted cutoff.
A different parameter matrix is permitted at each occurrence. -/
def ProductBasis (K : Type) [Field K] (Δ : Finset (Finset E)) (d n : ℕ)
    (s : ι → E →₀ ℕ) (r : ι → ℕ) : Prop :=
  SpecialBasis K Δ n (fun j : ProductIndex r d n => s j.1) (fun j => j.2.val)

/-- The special fibre hypothesis follows from bijectivity of the matrix
whose rows are face monomials and whose columns are shifted products. -/
theorem ProductBasis.of_bijective (A : Matrix (Fin d) E K)
    (h : Function.Bijective (Matrix.of fun (u : faceBall Δ n) (j : ProductIndex r d n) =>
      coeff u.val (parameterProduct A (s j.1) j.2.val)).mulVec) :
    ProductBasis K Δ d n s r :=
  SpecialBasis.of_bijective A h

/-- Relabeling the generators by an equivalence preserves the hypothesis.
This permits a numbered list of facets in one argument and the subtype
of a finite set of facets in another. -/
theorem ProductBasis.reindex [Fintype κ] (h : ProductBasis K Δ d n s r) (e : κ ≃ ι) :
    ProductBasis K Δ d n (s ∘ e) (r ∘ e) := by
  let f : ProductIndex (r ∘ e) d n ≃ ProductIndex r d n :=
    Equiv.sigmaCongr e fun _ => Equiv.refl _
  obtain ⟨hc,A,ha⟩ := h
  exact ⟨(Fintype.card_congr f).trans hc,A,ha.comp f f.injective⟩

variable (q : MvPolynomial E K →ₐ[K] B)

/-- Every polynomial in the cutoff is generically spanned by the allowed
parameter products in the quotient if each nonface leads a relation. -/
theorem ProductBasis.spanning (h : ProductBasis K Δ d n s r) (hm : DegreeFirst m)
    (hs : ∀ i, (s i).degree ≤ r i)
    (hl : ∀ u : E →₀ ℕ, u.degree ≤ n → u.support ∉ Δ →
      ∃ f, q f = 0 ∧ f ≠ 0 ∧ m.degree f = u) :
    Generically (fun A : Matrix (Fin d) E K => ∀ f ∈ restrictTotalDegree E K n,
      q f ∈ Submodule.span K {x | ∃ (i : ι) (β : Fin d →₀ ℕ),
        r i + β.degree ≤ n ∧ x = action q A β (q (monomial (s i) 1))}) := by
  unfold ProductBasis at h
  refine (h.spanning q.toLinearMap hm (fun j =>
    (Nat.add_le_add_right (hs j.1) _).trans (productIndex_bound j)) hl).imp ?_
  intro A ha f hf
  refine Submodule.span_mono ?_ (ha f hf)
  rintro _ ⟨j,rfl⟩
  exact ⟨j.1,j.2.val,productIndex_bound j,(action_monomial q A _ _).symm⟩

/-- Independence through total degree `n+b` supplies independence on
the product of all generator labels with any set of parameter powers
of degree at most `n`, provided every shift is at most `b`. -/
theorem ProductBasis.independent (h : ProductBasis K Δ d (n+b) s r)
    (hm : DegreeFirst m) (hs : ∀ i, (s i).degree ≤ r i) (hb : ∀ i, r i ≤ b)
    (hu : ∀ f, q f = 0 → f ≠ 0 → (m.degree f).degree ≤ n+b → (m.degree f).support ∉ Δ)
    (T : Finset (Fin d →₀ ℕ)) (hT : ∀ α ∈ T, α.degree ≤ n) :
    Generically (fun A : Matrix (Fin d) E K => LinearIndependent K
      (fun z : ι × ↥T => action q A z.2.val (q (monomial (s z.1) 1)))) := by
  unfold ProductBasis at h
  refine (h.independent q.toLinearMap hm (fun j =>
    (Nat.add_le_add_right (hs j.1) _).trans (productIndex_bound j)) hu).imp ?_
  intro A ha
  let f : ι × ↥T → ProductIndex r d (n+b) := fun z =>
    ⟨z.1,z.2.val,mem_filter.mpr ⟨mem_degreeBall.mpr ((hT _ z.2.property).trans
      (Nat.le_add_right n b)), Nat.add_le_add (hT _ z.2.property) (hb z.1)⟩⟩
  have hf : Function.Injective f := by
    intro x y e
    exact Prod.ext (congrArg Sigma.fst e)
      (Subtype.ext (congrArg (fun u : ProductIndex r d (n+b) => u.2.val) e))
  simp only [action_monomial]
  exact ha.comp f hf

end SymFun.HookRibbon.Circular.FiniteTransfer
