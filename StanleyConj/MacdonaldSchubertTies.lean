import StanleyConj.MacdonaldSchubertGrouping

/-!
# Tied output rows and individual coefficients

The equal-row case of the Hecke exchange relation, `marker_row.md`
(17 December 2026, version `af56f14ba8bd`), Lemma 1, equation (2).
In particular for a rectangle the sum at a fixed cardinality is zero
if and only if every summand is zero. The proof does not assume any
sign property of the Schubert contributions.
-/

noncomputable section
open Finset MvPolynomial KnopInterp KnopTopPart MacCongruence YoungDiagram
namespace SymFun.ColumnSplit

variable {n : ℕ}

/-- A polynomial in the interpolation orbit of `β` with value zero at
the ordered point has top component killed by the corresponding dual
eigenfunctional. No relation between the two labels is required. -/
theorem HasSpectrum.zero_of_eval {α β : Fin n → ℕ} {L : Alphabet n →ₗ[QQt] QQt}
    (h : HasSpectrum α L) {f : Alphabet n} (ho : f ∈ orbitSpace macQ macT β)
    (hz : eval (bar macQ macT α) f = 0) : L (homogeneousComponent (size β) f) = 0 := by
  conv_lhs => rw [eq_sum_E_of_mem_orbitSpace generic_macQ_macT ho]
  rw [map_sum, map_sum]
  refine sum_eq_zero fun γ hγ => ?_
  rw [map_smul, map_smul]
  by_cases he : γ = α
  · rw [he, hz, zero_div, zero_smul]
  rw [← size_eq_of_inOrbit (mem_orbitFin.mp hγ), h.off_diagonal he, smul_zero]

/-- The normalized Hecke operator fixes a dual coordinate when the
two adjacent exponents are equal. -/
theorem HasSpectrum.heckeBar_of_eq {α : Fin (n+1) → ℕ}
    {L : Alphabet (n+1) →ₗ[QQt] QQt} (h : HasSpectrum α L)
    (i : Fin n) (he : α i.castSucc = α i.succ) (f : Alphabet (n+1)) :
    L (heckeBar macT i f) = L f := by
  suffices L ∘ₗ heckeBar macT i = L from DFunLike.congr_fun this f
  apply ext_top_E
  intro β
  have hg := generic_macQ_macT
  have hb : E macQ macT β ∈ orbitSpace macQ macT β :=
    E_mem_orbitSpace hg ⟨Equiv.refl _,rfl⟩
  have hz := h.zero_of_eval ((orbitSpace macQ macT β).sub_mem
    (heckeBar_mem_orbitSpace hg i hb) hb) (by
      rw [map_sub, eval_heckeBar_bar_of_eq hg he, sub_self])
  rw [map_sub, map_sub, sub_eq_zero, homogeneousComponent_map_of_isHomogeneous _
    (fun _ _ => isHomogeneous_heckeBar macT i)] at hz
  exact hz

/-- With constant exponents every normalized adjacent operator fixes
the ordered functional, including unused indices in `heckeBarN`. -/
theorem HasSpectrum.position_of_constant {α : Fin n → ℕ} {L : Alphabet n →ₗ[QQt] QQt}
    (h : HasSpectrum α L) (ha : ∀ i j, α i = α j) (i : ℕ) (f : Alphabet n) (hn : 0 < n) :
    L (positionHecke n i f) = macT⁻¹ * L f := by
  cases n with
  | zero => omega
  | succ m =>
    rw [positionHecke, LinearMap.smul_apply, map_smul, smul_eq_mul, heckeBarN]
    split
    · rw [h.heckeBar_of_eq _ (ha _ _)]
    rfl

/-- For a rectangular output, a shuffle multiplies the functional by
a nonpositive integral power of `t`. -/
theorem HasSpectrum.word_of_constant {α : Fin n → ℕ} {L : Alphabet n →ₗ[QQt] QQt}
    (h : HasSpectrum α L) (ha : ∀ i j, α i = α j) (I : Finset (Fin n)) :
    ∃ d : ℕ, ∀ f, L (positionWord I n f) = (macT⁻¹)^d * L f := by
  by_cases hn : 0 < n
  · have hl (l : List ℕ) (f : Alphabet n) :
        L ((l.map (positionHecke n)).prod f) = (macT⁻¹)^l.length * L f := by
      induction l generalizing f with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
          h.position_of_constant ha _ _ hn, ih, List.length_cons, pow_succ', mul_assoc]
    suffices ∀ m, ∃ d : ℕ, ∀ f, L (positionWord I m f) = (macT⁻¹)^d * L f from this n
    intro m
    induction m with
    | zero => exact ⟨0, fun f => by simp [positionWord]⟩
    | succ m ih =>
      obtain ⟨d,hd⟩ := ih
      rw [positionWord]
      split
      · let j := (I.filter (fun i => i.val < m)).card
        exact ⟨d + (List.range' j (m-j)).reverse.length, fun f => by
          rw [Module.End.mul_apply, hd, hl, pow_add, mul_assoc]⟩
      exact ⟨d,hd⟩
  have he : n = 0 := by omega
  subst n
  exact ⟨0, fun f => by simp [positionWord]⟩

/-- A nonempty sum of inverse powers cannot cancel: invert the
parameters and specialize the resulting polynomial at `t = 1`. -/
theorem sum_inv_pow_ne_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (d : ι → ℕ) :
    ∑ i ∈ s, (macT⁻¹)^(d i) ≠ 0 := by
  obtain ⟨φ,_,ht⟩ := exists_inversion
  intro hz
  have he := congrArg φ hz
  simp only [map_sum, map_pow, map_inv₀, ht, inv_inv, map_zero] at he
  have hp : (∑ i ∈ s, (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)^(d i)) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    rw [map_sum, map_zero]
    simp only [map_pow]
    exact he
  have hc := congrArg (eval (fun _ : Fin 2 => (1 : ℚ))) hp
  simp only [map_sum, map_pow, eval_X, one_pow, sum_const, nsmul_eq_mul, mul_one, map_zero] at hc
  exact (Nat.cast_ne_zero.mpr hs.card_pos.ne' : (s.card : ℚ) ≠ 0) hc

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- For equal output rows, the grouped zero forces each individual
zero at that cardinality. This argument works for arbitrary inputs. -/
theorem schubertCoefficient_zero_of_ties (hp : IsMacdonaldP macQ macT P)
    (ht : ∀ i j : Fin lam.length, lam.rowLen i = lam.rowLen j)
    (S : Finset (Fin lam.length)) (hz : columnCoefficient hp μ ν lam Sᶜ.card = 0) :
    schubertCoefficient hp μ ν lam S = 0 := by
  let n := lam.length
  let j := Sᶜ.card
  let W := (univ : Finset (Fin n)).powersetCard j
  let α := ydFun n (shortened lam)
  have ha : ∀ i k, α i = α k := by
    intro i k
    change (MacdonaldFlow.remainder lam).rowLen i = (MacdonaldFlow.remainder lam).rowLen k
    rw [MacdonaldFlow.rowLen_remainder, MacdonaldFlow.rowLen_remainder, ht i k]
  have h : HasSpectrum α (orderedFunctional hp lam) := (orderedFunctional_spec hp lam).1
  choose d hd using h.word_of_constant ha
  let c := macT^(j*(n-j)) * orderedFunctional hp lam (positionPolynomial hp μ ν n j)
  have hv (I : Finset (Fin n)) (hi : I ∈ W) :
      schubertCoefficient hp μ ν lam Iᶜ = (macT⁻¹)^(d I) * c := by
    have he : I.card = j := (mem_powersetCard.mp hi).2
    rw [schubertCoefficient, compl_compl, card_compl, Fintype.card_fin, he, hd, mul_left_comm]
  have hs : Sᶜ ∈ W := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have hc := (sum_schubertCoefficient_card hp μ ν lam j).trans hz
  rw [sum_congr rfl hv, ← sum_mul] at hc
  have he := hv _ hs
  rw [compl_compl, (mul_eq_zero.mp hc).resolve_left (sum_inv_pow_ne_zero W ⟨_,hs⟩ d),
    mul_zero] at he
  exact he

end SymFun.ColumnSplit
