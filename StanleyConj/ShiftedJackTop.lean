import StanleyConj.ShiftedJackInterpolation
import StanleyConj.GeoJackPoly

/-!
# Top degree of the shifted Jack product

A normalization check for the two integrality results. The family defined by the
character expansion recovers the ordinary norm-cleared Jack pairing in top degree.
-/

open SymFun MvPolynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha

/-- The component at the sum of two degree bounds multiplies the corresponding
components, also when one of the bounds is strict. -/
private theorem top_mul {N a b : ℕ} {f g : NodePoly N}
    (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    homogeneousComponent (a + b) (f * g) =
      homogeneousComponent a f * homogeneousComponent b g := by
  have hd := totalDegree_mul f g
  rcases hf.eq_or_lt with h | h
  · rcases hg.eq_or_lt with h' | h'
    · rw [← h, ← h', Geo.JackPoly.homogeneousComponent_mul_top]
    · rw [homogeneousComponent_eq_zero _ _ (by omega : (f * g).totalDegree < a + b),
        homogeneousComponent_eq_zero _ _ h', mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega : (f * g).totalDegree < a + b),
      homogeneousComponent_eq_zero _ _ h, zero_mul]

/-- In degree `|μ| + |ν|` the shifted pairing equals the ordinary Jack pairing.
The product of the two interpolants and the interpolant of the ordinary product
have equal top terms, so their difference has zero projection at this size. -/
theorem pairing_top_of_interpolation {P : YoungDiagram → SymFun K} (hP : IsJackP α P)
    (hs : HasShiftPolynomial P) (hb : HasBarOperator) {μ ν lam : YoungDiagram}
    (he : μ.size + ν.size = lam.size) :
    pairing P μ ν lam = jackPair α P μ ν lam := by
  let N := lam.size + 1
  have hn : 0 < N := Nat.succ_pos _
  have hl : lam.size ≤ N := Nat.le_succ _
  have hj (σ : YoungDiagram) : SymFun.IsHomogeneous (jackJ α P σ) σ.size :=
    isHomogeneous_smul (hP.homogeneous σ) _
  have lift (σ : YoungDiagram) (hd : σ.size ≤ N) :=
    integral_lift hs hb hn hd (hj σ) (jack_toPoly_mem hP σ N)
  obtain ⟨f, hf, hfs, hfd, hft, hfv⟩ := lift μ (by omega)
  obtain ⟨g, hg, hgs, hgd, hgt, hgv⟩ := lift ν (by omega)
  let J := jackJ α P μ * jackJ α P ν
  have hJ : SymFun.IsHomogeneous J lam.size := by
    rw [← he]
    exact IsWeightedHomogeneous.mul (hj μ) (hj ν)
  have htop : homogeneousComponent lam.size (f * g) = toPoly N J := by
    unfold J
    rw [← he, top_mul hfd hgd, hft, hgt, map_mul]
  have hi : toPoly N J ∈ lattice N := by
    unfold J
    rw [map_mul]
    exact (lattice N).mul_mem (jack_toPoly_mem hP μ N) (jack_toPoly_mem hP ν N)
  obtain ⟨q, hq, hqs, hqd, hqt, hqv⟩ := integral_lift hs hb hn hl hJ hi
  have hd : ∀ m ∈ (f * g).support, Finsupp.degree m < lam.size + 1 := by
    intro m hm
    exact Nat.lt_succ_of_le ((le_totalDegree hm).trans
      ((totalDegree_mul f g).trans ((Nat.add_le_add hfd hgd).trans_eq he)))
  have hz := project_integral hP hs hb hn hl lam.size (by omega)
    (F := shiftedJ P μ * shiftedJ P ν - shift P J)
    ((lattice N).sub_mem ((lattice N).mul_mem hf hg) hq) ((hfs.mul hgs).sub hqs)
    (support_sub_lift hd hqd (hqt.trans htop.symm)) (fun κ hk => by
      have hlen := κ.length_le_size.trans (hk.trans hl)
      rw [map_sub, map_mul, hfv κ hlen, hgv κ hlen, hqv κ hlen]
      rfl)
  have heq := hz.2 le_rfl
  rw [map_sub, sub_eq_zero, project_shift hP lam hJ, if_pos rfl, shift_on_size P hJ] at heq
  rw [pairing, heq, mul_div_cancel₀ _ (pow_ne_zero _ (show α ≠ 0 from RatFunc.X_ne_zero))]
  rfl

end ShiftedJack
