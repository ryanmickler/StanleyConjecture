import StanleyConj.HoneycombJoin

/-!
# Translation of the second child to x = 1

Translate the family on a reduced affine base before specializing it to
dual numbers. This keeps the tangent on the reduced union correspondence.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Etale ChartBasis Isospectral MvPolynomial
variable {α β ρ : YoungDiagram} {T A B : Triple}

variable {R S : Type} [CommRing R] [CommRing S]

/-- The plane over the coefficient ring. -/
abbrev PlaneOver (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

/-- Substitution by x−1 moves the support to the right by one. -/
def shift (R : Type) [CommRing R] : PlaneOver R ≃ₐ[R] PlaneOver R :=
  planeTranslation ![-1,0]

/-- The effect of translation on the abscissa. -/
@[simp] theorem shift_x : shift R (X 0) = X 0 - 1 := by
  change aeval (fun i => X i + C (![-1,0] i : R)) (X 0) = _
  simp [sub_eq_add_neg]

/-- The ordinate is unchanged. -/
@[simp] theorem shift_y : shift R (X 1) = X 1 := by
  change aeval (fun i => X i + C (![-1,0] i : R)) (X 1) = _
  simp

/-- The image ideal under translation by one. -/
def shifted (I : Ideal (PlaneOver R)) := I.map (shift R).toRingEquiv.toRingHom

/-- Translation commutes with change of coefficients. -/
theorem map_shifted (f : R →+* S) (I : Ideal (PlaneOver R)) :
    Ideal.map (MvPolynomial.map f) (shifted I) = shifted (I.map (MvPolynomial.map f)) := by
  unfold shifted
  rw [Ideal.map_map,Ideal.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.map f (shift R (C r)) = shift S (MvPolynomial.map f (C r))
    have hc (T : Type) [CommRing T] (t : T) : shift T (C t) = C t := (shift T).commutes t
    rw [hc,map_C,hc]
  · intro i
    change MvPolynomial.map f (shift R (X i)) = shift S (MvPolynomial.map f (X i))
    fin_cases i <;> simp

/-- Translation preserves the prescribed monomial basis over any
nonzero base. The binomial expansion stays in the same row. -/
theorem shifted_basis [Nontrivial R] {I : Ideal (PlaneOver R)} (h : MonomialBasisOf ρ I) :
    MonomialBasisOf ρ (shifted I) := by
  let e := Ideal.quotientEquivAlg I (shifted I) (shift R) rfl
  let b := (Module.Basis.mk h.1 h.2.ge).map e.toLinearEquiv
  let U := Submodule.span R (Set.range fun c : Cell ρ =>
    Ideal.Quotient.mk (shifted I) (cellMono c.1))
  have hs : ⊤ ≤ U := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨i,j⟩,hc⟩,rfl⟩
    simp only [b,Module.Basis.map_apply,Module.Basis.mk_apply]
    change Ideal.Quotient.mk (shifted I) (shift R (cellMono (i,j))) ∈ U
    have he : shift R (cellMono (i,j)) =
        ∑ k ∈ Finset.range (j+1), (((-1:R) ^ (j-k)) * (j.choose k : R)) •
          (cellMono (i,k) : PlaneOver R) := by
      simp only [cellMono,map_mul,map_pow,shift_x,shift_y,sub_eq_add_neg,add_pow,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← C_mul',map_mul,map_pow,map_natCast,map_neg,map_one]
      ring
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro k hk
    change Ideal.Quotient.mkₐ R (shifted I) (_ • _) ∈ U
    rw [map_smul]
    exact U.smul_mem _ (Submodule.subset_span
      ⟨⟨(i,k),ρ.up_left_mem le_rfl (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hc⟩,rfl⟩)
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hs
    (finrank_eq_card_basis b).symm,top_unique hs⟩

/-- The chart and ideal conditions for one translated family. -/
structure ShiftedPoint (x y : ChartVar ρ → R) : Prop where
  /-- Chart condition before translation. -/
  source : IsChartPoint ρ x
  /-- Chart condition after translation. -/
  target : IsChartPoint ρ y
  /-- The ideal is obtained by substituting x−1. -/
  ideal : pointIdeal ρ y = shifted (pointIdeal ρ x)

/-- The translation of a chart family exists over its base. -/
theorem shift_chart [Nontrivial R] {x : ChartVar ρ → R} (hx : IsChartPoint ρ x) :
    ∃ y, ShiftedPoint x y := by
  obtain ⟨y,⟨hy,he⟩,-⟩ := chart_of_monomialBasis _ _ (shifted_basis (chart_monomialBasis ρ x hx).1)
  exact ⟨y,hx,hy,he⟩

/-- Translation of a chart family specializes to the translation of the fibre. -/
theorem ShiftedPoint.map {x y : ChartVar ρ → R} (h : ShiftedPoint x y) (f : R →+* S) :
    ShiftedPoint (f ∘ x) (f ∘ y) := by
  refine ⟨h.source.map f,h.target.map f,?_⟩
  rw [← map_pointIdeal f h.target,← map_pointIdeal f h.source,h.ideal,map_shifted]

/-- A single side of a triple over the dual numbers. -/
def sideDual (T : Triple) (z : Family T (DualNumber ℂ)) (s : Fin 3) : ChartVar (T.part s) → DualNumber ℂ :=
  if h : s = 0 then by subst s; exact first z
  else if k : s = 1 then by subst s; exact second z
  else by rw [Triple.part, if_neg h, if_neg k]; exact third z


/-- Translating all three ideals by the same amount preserves the graph. -/
theorem shifted_graph {x y : Vectors B} (h : x ∈ unionSet B.μ B.ν B.lam)
    (hm : ShiftedPoint (comp1 x) (comp1 y)) (hn : ShiftedPoint (comp2 x) (comp2 y))
    (hl : ShiftedPoint (comp3 x) (comp3 y)) : y ∈ unionSet B.μ B.ν B.lam := by
  obtain ⟨_,_,_,hd,he⟩ := h
  refine ⟨hm.target,hn.target,hl.target,?_,?_⟩
  · rw [hm.ideal,hn.ideal,shifted,shifted,← Ideal.map_sup,hd,Ideal.map_top]
  · rw [hl.ideal,hm.ideal,hn.ideal,he]
    exact map_inf_of_isCoprime _ (Ideal.isCoprime_iff_sup_eq.mpr hd)

/-- A tangent on the reduced union translates to a tangent on the same
reduced union, and the translation is exact on the dual number ideals. -/
theorem shift_tangent (hb : B.One) {x w : Vectors B}
    (hx : x ∈ zeroLocus ℂ (unionIdeal B.μ B.ν B.lam))
    (hw : w ∈ tanAt (unionIdeal B.μ B.ν B.lam) x) :
    ∃ y ∈ zeroLocus ℂ (unionIdeal B.μ B.ν B.lam),
      ∃ v ∈ tanAt (unionIdeal B.μ B.ν B.lam) y,
        ∀ s, ShiftedPoint (infinitesimal (side B x s) (side B w s))
          (infinitesimal (side B y s) (side B v s)) := by
  obtain ⟨D,_,_,_,_,a,g,u,hr,h₁,h₂,h₃,hx',hw',hf⟩ :=
    union_base (lrCoeff_eq_one_size hb).symm hx hw
  let : Nontrivial D := g.toRingHom.domain_nontrivial
  obtain ⟨m,hm⟩ := shift_chart h₁
  obtain ⟨n,hn⟩ := shift_chart h₂
  obtain ⟨l,hl⟩ := shift_chart h₃
  let z := triple m n l
  obtain ⟨hy,hv⟩ := specialize (S := unionSet B.μ B.ν B.lam) (t := 1) hr g (by simp) z
    (fun p hp _ => shifted_graph (hf p hp) (hm.map p.toRingHom)
      (hn.map p.toRingHom) (hl.map p.toRingHom))
  refine ⟨_,hy,_,hv,?_⟩
  have he (v : Family B D) (s : Fin 3) :
      infinitesimal (side B (residue ∘ g ∘ v) s) (side B (TrivSqZeroExt.snd ∘ g ∘ v) s) =
        sideDual B (g ∘ v) s := by
    fin_cases s <;> funext j <;> exact TrivSqZeroExt.inl_fst_add_inr_snd_eq _
  intro s
  rw [← hx',← hw',he,he]
  fin_cases s
  · exact hm.map g.toRingHom
  · exact hn.map g.toRingHom
  · exact hl.map g.toRingHom

end UnionCorr.StanleySmooth.Honeycomb
end
