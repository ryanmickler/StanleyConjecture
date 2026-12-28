import StanleyConj.GenKTTJetExp
import StanleyConj.GenKTTConormalWeight

/-!
# Horizontal weights of the exponential on finite jets

The field of `GenKTTSeparatingField` preserves horizontal weight and lowers vertical weight by one.
We prove that its exponential on jets preserves horizontal weight: the exponential of a polynomial
of horizontal weight c is the class of a polynomial of horizontal weight c. The statements are about
representatives, because the ideal of a point that is not horizontally fixed is not homogeneous. The
only hypothesis on the point is that the iterated derivatives of each polynomial eventually vanish
in the jet algebra. `GenKTTJetTransport` uses this for the equivariance under horizontal scaling.
-/

namespace UnionCorr.KTT

open MvPolynomial StanleySmooth.Horn

variable {T : Triple} {H : T.V → MvPolynomial T.V ℂ}
    (hH : ∀ i, (H i).IsWeightedHomogeneous T.w (T.w i - Finsupp.single .e2 1))

include hH

/-- If `f` is homogeneous of horizontal weight `c`, then so is every iterated derivative of `f`
along the field. The monomials of `f` can have different vertical weights. -/
theorem along_iterate_horizontal {f : MvPolynomial T.V ℂ} {c : ℤ}
    (hf : f.IsWeightedHomogeneous T.horizontal c) (n : ℕ) :
    ((Flow.along H)^[n] f).IsWeightedHomogeneous T.horizontal c := by
  have hw (i : T.V) : (H i).IsWeightedHomogeneous T.horizontal (T.horizontal i) := by
    intro d hd
    have he := DFunLike.congr_fun (hH i hd) .e1
    simpa only [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finsupp.nsmul_apply, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne (by decide : TBasis.e1 ≠ .e2), sub_zero, Triple.horizontal] using he
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', Flow.along]
    refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    have hd := ih.pderiv (i := i) (sub_add_cancel c (T.horizontal i))
    simpa only [sub_add_cancel] using hd.mul (hw i)

variable {p : T.V → ℂ} {m : ℕ}
    (hp : ∀ f : MvPolynomial T.V ℂ, ∃ N : ℕ, ∀ n ≥ N,
      (Flow.along H)^[n] f ∈ WGA.ptIdeal p ^ m) (s : ℂ)

/-- Suppose that the iterated derivatives of each polynomial eventually vanish in the jet algebra of
order `m` at `p`. If `f` has horizontal weight `c`, then its time-`s` exponential is the class of a
polynomial of horizontal weight `c`. -/
theorem jetExp_horizontal {f : MvPolynomial T.V ℂ} {c : ℤ}
    (hf : f.IsWeightedHomogeneous T.horizontal c) :
    ∃ g : MvPolynomial T.V ℂ, g.IsWeightedHomogeneous T.horizontal c ∧
      Ideal.Quotient.mk (WGA.ptIdeal p ^ m) g = jetExp p m H hp s f := by
  obtain ⟨N, hN⟩ := hp f
  refine ⟨∑ n ∈ Finset.range N, (s ^ n / (n.factorial : ℂ)) • ((Flow.along H)^[n] f),
    IsWeightedHomogeneous.sum _ _ _ (fun n _ => ?_), ?_⟩
  · rw [← C_mul']
    exact (along_iterate_horizontal hH hf n).C_mul _
  · rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, jetExp_eq_sum p m H hp s f hN]
    simp only [map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk]

/-- The time-`s` exponential of the chart coordinate `i` is the class of a polynomial with the
horizontal weight of `i`. This is `jetExp_horizontal` for a single variable. -/
theorem jetExp_X_horizontal (i : T.V) :
    ∃ g : MvPolynomial T.V ℂ, g.IsWeightedHomogeneous (fun j => T.w j .e1) (T.w i .e1) ∧
      Ideal.Quotient.mk (WGA.ptIdeal p ^ m) g = jetExp p m H hp s (X i) :=
  jetExp_horizontal hH hp s (isWeightedHomogeneous_X ℂ T.horizontal i)

end UnionCorr.KTT
