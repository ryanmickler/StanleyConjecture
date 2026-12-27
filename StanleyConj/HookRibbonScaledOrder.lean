import StanleyConj.HookRibbonScaledOrderSites

/-!
# The exact generic physical order for a hook

For the normalized coefficient of (11) in
`notes/hook_family/scaled_dilation.md` at `93513a9`, the order at
`q=s=u=1` with the ratios independent counts just the linear equations.
The `p²+1` factors from the circular complex give differences in the
full set of variables but impose no further power of the physical ideal.
At multiplicity one we have the original linear presentation.

The proof is a deduction from the interval formula and the normal count
in the cited note. The ideal statement and the positive leading term on
a test line are proved here.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Circular Finset Geo UnionCorr UnionCorr.StairTC Nodal
open SymFun.HookRibbon.Scaled.Order MacdonaldFlow StanleySum UnionCorr.StanleySmooth

variable {a b : ℕ} {μ ν lam : YoungDiagram} {r l : ℕ}

namespace Partition

variable (P : Partition a b) (T : Diagram a b)

/-- Separate the common product of linear factors from the matrix sum
in (11). We orient the factors as character minus one throughout. -/
theorem factored {k : Fin P.n} (hk : P.Least k) :
    T.sectionCoefficient (equivariant _) / laurent T.common =
      algebraMap _ (Rat (Dir (a+b+1)))
        (linearPart (fun i => normal (equivariant _) (T.normals i)) *
          matrixPart (P.excess T (equivariant _) k)
            (chamber (equivariant _) T.x T.y).siteWeight (fun i => univ \ P.F i)) := by
  have hh := P.normalized_formula T (equivariant _) hk
  rw [P.minimum_eq_common T hk] at hh
  refine hh.trans ?_
  simp only [linearPart, matrixPart, map_mul, map_prod, map_sub, map_one, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [orient_even (fun e => character (oriented T (equivariant _) e)) _ (by
    rw [P.omitted_card]
    exact even_two_mul _), omitted, prod_disjSum]
  simp only [oriented, Sum.elim_inl, Sum.elim_inr, character]
  ac_rfl

/-- The codimension of the linear part of the matrix presentation. -/
theorem linear_card (k : Fin P.n) :
    Fintype.card (NormalIndex T.μ T.lam T.arm T.leg) + ((a+b+1)^2+1) =
      2*T.lam.size := by
  have he := P.omitted_card T k
  rw [omitted, card_disjSum, card_univ, (P.counts k).1] at he
  exact he

end Partition

/-- Exact physical order of the normalized matrix section for any
diagram. The lower bound comes from the common linear product. Each
oriented matrix monomial contains a ratio, making the residual sum
strictly positive on the test line at ratios greater than one. -/
theorem Diagram.generic_order (T : Diagram a b) :
    ExactOrder (2*T.lam.size - ((a+b+1)^2+1))
      (T.sectionCoefficient (equivariant _) / laurent T.common) := by
  obtain ⟨P⟩ := Partition.exists_partition a b
  obtain ⟨k,hk⟩ := P.least_exists
  let _ : Nonempty (Fin P.n) := ⟨k⟩
  have he := P.linear_card T k
  have hc : 2*T.lam.size - ((a+b+1)^2+1) =
      Fintype.card (NormalIndex T.μ T.lam T.arm T.leg) := by omega
  rw [P.factored T hk, hc]
  exact product_order (fun i => normal_physical _ (T.normals i))
    (fun i => normal_ne _ (T.signs i)) _ (matrix_ratio T.x T.y) _

/-- The smooth normalized coefficient has full physical order `2N`.
The ratio variables do not occur in the uncut linear presentation. -/
theorem smooth_generic_order (p : ℕ) (hc : lrCoeff μ ν lam = 1)
    {A : Finset (Box μ ν lam)} (hL : KTCLinear μ ν lam A) :
    ExactOrder (2*lam.size)
      (smoothCoefficient (equivariant p) A / laurent (smoothUnit lam.size)) := by
  let f : Dir p → ℤ :=
    outside (smoothWeight A) (armSum μ + armSum ν) (legSum lam + lam.size)
  have hz := smooth_plane_zero p hc hL
  have hq : f .q = 0 := congrFun hz 0
  have hs : f .s = 0 := congrFun hz 1
  have hf : smoothUnit lam.size = f := by
    funext j
    cases j with
    | q => exact hq.symm
    | s => exact hs.symm
    | u =>
      unfold f at hs ⊢
      rw [outside_u, hs, zero_add, smooth_lower hc hL]
      rfl
    | ratio v => exact (outside_ratio _ _ _ _).symm
  have hcard : Fintype.card (Box μ ν lam) = 2*lam.size := by
    have hsize := lrCoeff_eq_one_size hc
    simp only [Box, Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] at *
    omega
  let w := fun i => normal (equivariant p) (smoothWeight A i)
  have hw (i) : Physical (w i) := normal_physical _ _
  have hn (i) : w i ≠ 0 := normal_ne _ (smooth_sign A i)
  rw [← hcard]
  refine ⟨linearPart w, ?_, linear_mem hw, ?_⟩
  · rw [smoothCoefficient, external_eq _ _ _ _ (smooth_sign A), smooth_lower hc hL,
      (show Even (lam.size+lam.size) from ⟨_, rfl⟩).neg_one_pow, one_mul, hf]
    have hne : laurent f ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (indet_ne_zero j)
    change _ = laurent f * (∏ i, (1 - character (w i))) / laurent f
    rw [mul_div_cancel_left₀ _ hne, orient_even (fun i => character (w i)) _ (by
      rw [card_univ,hcard]; exact even_two_mul _)]
    simp only [linearPart, map_prod, map_sub, map_one, character]
  · obtain ⟨g,he,hg⟩ := linear_leading hw hn (fun _ => 2)
    exact not_mem_succ he hg

/-- **Exact order with independent ratios for every supported hook.**
For ordinary multiplicity greater than one it is `2N-(p²+1)`, where
`p` is the number of ribbons. At multiplicity one it is `2N`.
Off support the coefficient vanishes identically. -/
theorem equivariant_order (hc : SchurSupported μ (hookShape r l) lam) :
    ExactOrder (if lrCoeff μ (hookShape r l) lam = 1 then 2*lam.size
      else 2*lam.size - ((ribbons μ lam r l)^2+1))
      (coefficient μ lam r l (equivariant _) / laurent (common μ lam r l)) := by
  rw [coefficient, dite_eq_left hc]
  by_cases h : lrCoeff μ (hookShape r l) lam = 1
  · have he : common μ lam r l = smoothUnit lam.size := by
      funext j
      cases j <;> simp [common, smoothUnit, lowest, hc, h]
    rw [ite_eq_left h, dite_eq_left h, he]
    exact smooth_generic_order _ h (exists_linear h).choose_spec
  · let T := (exists_chart hc).choose
    have hl : T.lam = lam := (exists_chart hc).choose_spec.2.1
    have he : common μ lam r l = T.common := by
      funext j
      cases j <;> simp [common, Diagram.common, lowest, hc, h, hl]
    rw [ite_eq_right h, dite_eq_right h, he]
    have ht := T.generic_order
    rw [hl] at ht
    exact ht

/-- At higher multiplicity the expansion of total difference degree
`2N` must use ratio differences. No polynomial representative of the
normalized coefficient belongs to the `2N`th power of the ideal generated
by `q-1,s-1,u-1` alone. -/
theorem not_full_physical_order (hc : 1 < lrCoeff μ (hookShape r l) lam)
    {f : MvPolynomial (Dir (ribbons μ lam r l)) ℚ}
    (hf : algebraMap _ (Rat _) f = coefficient μ lam r l (equivariant _) /
      laurent (common μ lam r l)) :
    f ∉ physicalIdeal (ribbons μ lam r l) ^ (2*lam.size) := by
  have hs : SchurSupported μ (hookShape r l) lam := zero_lt_one.trans hc
  have ht := equivariant_order hs
  rw [ite_eq_right (ne_of_gt hc)] at ht
  obtain ⟨g,hg,_,hn⟩ := ht
  have he : f = g := IsFractionRing.injective _ _ (hf.trans hg.symm)
  have hd : 0 < lam.size := by
    have hu := hs.size
    rw [size_hookShape] at hu
    omega
  rw [he]
  exact fun h => hn (Ideal.pow_le_pow_right (by omega) h)

end SymFun.HookRibbon.Scaled
