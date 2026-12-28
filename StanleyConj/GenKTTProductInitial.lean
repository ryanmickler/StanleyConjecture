import StanleyConj.WGALow

/-!
# Tangent cones of products in Geometric KTT

The tangent cone at the origin of a product of two schemes is the product of their tangent cones.
Section 6 of `notes/geometric_ktt/horn_separation.md` uses this at the point where the rows of the
two children have disjoint supports. The statement is Lemma 4.4(b) of `window_germ_algebraic.tex`
(unpublished, 8 December 2026, lines 604–606 and 629–648) in the notation `prodIdeal`. Its proof,
`WGA.lowFormDisjoint`, extends the two homogeneous-component maps modulo the respective cone
ideals and tensors them in each bidegree.
-/

namespace UnionCorr.KTT

/-- The tangent cone at the origin of the product of two schemes is the product of their
tangent cones. This is an equality of ideals. The two ideals `I` and `J` are arbitrary, and
neither set of variables needs to be finite. -/
theorem tangentConeIdeal_prodIdeal {σ τ : Type}
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) :
    tangentConeIdeal (prodIdeal I J) = prodIdeal (tangentConeIdeal I) (tangentConeIdeal J) :=
  WGA.lowFormDisjoint σ τ I J

end UnionCorr.KTT
