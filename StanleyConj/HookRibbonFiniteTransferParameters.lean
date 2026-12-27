import StanleyConj.HookRibbonFiniteTransferProducts
import StanleyConj.HookRibbonParameterIntervals
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# From the two special bases to the finite parameter tests

The target is `ParameterTests` of `StanleyConj/HookRibbonParameterIntervals.lean`. We
apply the two matrix transfers of Codex, *Finite transfer for the circular initial ideal*,
unpublished `hook-transfer/progress.md` at `bbcaac4`, §3. The total circular cutoff
includes the degree of the restriction monomial as well as the cutoff on parameter powers
in the Hall comparison.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset MvPolynomial

variable {E K B X : Type} [Fintype E] [DecidableEq E] [Field K]
  {a b m n : ℕ} {P : Finset X} {r : X → ℕ}
  {D : Fin m → Finset (Site (a+b+1))}
  {Γ Δ : Finset (Finset E)} {p c : MonomialOrder.{0,0} E}
  {u : Fin m → E →₀ ℕ} {v : X → E →₀ ℕ}

/-- **Generic parameter tests.** The prefix basis is needed only at
the degrees of the circular restrictions. The circular basis is needed
once at the parameter cutoff plus the common bound on those degrees.
The two leading tests are required only in these finite ranges. The
images of all products use a single matrix of linear parameters. -/
theorem generically_parameterTests [CommRing B] [Algebra K B]
    (q : MvPolynomial E K →ₐ[K] B)
    (hp : DegreeFirst p) (hc : DegreeFirst c)
    (hu : ∀ i, (u i).degree ≤ (D i).card)
    (hv : ∀ j ∈ P, (v j).degree ≤ r j)
    (hb : ∀ i, (D i).card ≤ facetSize a b)
    (hl : ∀ z : E →₀ ℕ, z.degree ≤ facetSize a b → z.support ∉ Γ →
      ∃ f, q f = 0 ∧ f ≠ 0 ∧ p.degree f = z)
    (hh : ∀ f, q f = 0 → f ≠ 0 → (c.degree f).degree ≤ n + facetSize a b →
      (c.degree f).support ∉ Δ)
    (hΓ : ∀ i, ProductBasis K Γ (facetSize a b) (D i).card
      (fun j : P => v j.val) (fun j : P => r j.val))
    (hΔ : ProductBasis K Δ (facetSize a b) (n + facetSize a b) u (fun i => (D i).card)) :
    Generically (fun A : Matrix (Fin (facetSize a b)) E K =>
      ParameterTests (a := a) (b := b) P r D n (action q A)
        (fun i => q (monomial (u i) 1)) (fun j => q (monomial (v j) 1))) := by
  have hli := hΔ.independent q hc hu hb hh (fullPowers (facetSize a b) n)
    (fun _ hz => (mem_exactSupportBall.mp hz).1)
  have hs := generically_forall (fun i =>
    (hΓ i).spanning q hp (fun j => hv j.val j.property)
      (fun z hz => hl z (hz.trans (hb i))))
  refine (hli.and hs).imp ?_
  rintro A ⟨hi,hs⟩
  refine ⟨action_add q A,hi,fun i => hs i (monomial (u i) 1) ?_⟩
  rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
  exact hu i

/-- **Common quotient form of the parameter tests.** Over an infinite
field the prefix nonfaces leading in the ideal, the circular faces being
standard, and the indicated special fibre bases suffice. The conclusion
can be passed directly to `ParameterTests.intervals` at any Hall cutoff.
There is no homogeneity or radicality assumption on the ideal. -/
theorem parameterTests_of_bases [Infinite K] (I : Ideal (MvPolynomial E K))
    (hp : DegreeFirst p) (hc : DegreeFirst c)
    (hu : ∀ i, (u i).degree ≤ (D i).card)
    (hv : ∀ j ∈ P, (v j).degree ≤ r j)
    (hb : ∀ i, (D i).card ≤ facetSize a b)
    (hl : ∀ z : E →₀ ℕ, z.support ∉ Γ → ∃ f ∈ I, f ≠ 0 ∧ p.degree f = z)
    (hh : ∀ f ∈ I, f ≠ 0 → (c.degree f).support ∉ Δ)
    (hΓ : ∀ i, ProductBasis K Γ (facetSize a b) (D i).card
      (fun j : P => v j.val) (fun j : P => r j.val))
    (hΔ : ProductBasis K Δ (facetSize a b) (n + facetSize a b) u (fun i => (D i).card)) :
    ∃ A : Matrix (Fin (facetSize a b)) E K,
      ParameterTests (a := a) (b := b) P r D n (action (Ideal.Quotient.mkₐ K I) A)
        (fun i => Ideal.Quotient.mk I (monomial (u i) 1))
        (fun j => Ideal.Quotient.mk I (monomial (v j) 1)) := by
  refine (generically_parameterTests (Ideal.Quotient.mkₐ K I) hp hc hu hv hb
    ?_ ?_ hΓ hΔ).exists
  · intro z _ hz
    obtain ⟨f,hf,hf0,he⟩ := hl z hz
    exact ⟨f,Ideal.Quotient.eq_zero_iff_mem.mpr hf,hf0,he⟩
  · intro f hf hf0 _
    exact hh f (Ideal.Quotient.eq_zero_iff_mem.mp hf) hf0

end SymFun.HookRibbon.Circular.FiniteTransfer
