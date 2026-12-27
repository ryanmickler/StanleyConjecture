import StanleyConj.MacdonaldSchubert

/-!
# Ordered eigenfunctionals from the top parts of Knop's interpolation basis

We use the homogeneous part of the dual coordinate in Knop's basis.
This avoids assuming an eigenbasis or braid relations. The reciprocal
spectrum is the one in `MacdonaldSchubert.orderedInv`.
-/

noncomputable section
open Finset MvPolynomial KnopInterp KnopTopPart MacCongruence
namespace SymFun.ColumnSplit

variable {n : ℕ}

/-- The ordered inverse eigenrelations before imposing the symmetric normalization. -/
def HasSpectrum (α : Fin n → ℕ) (L : Alphabet n →ₗ[QQt] QQt) : Prop :=
  ∀ i f, L (orderedInv n i f) = (bar macQ macT α i)⁻¹ * L f

/-- Knop's interpolation basis, including all degrees. -/
def interpolationBasis (m : ℕ) : Module.Basis (Fin m → ℕ) QQt (Alphabet m) :=
  Module.Basis.mk (knop_q_alg_9603028v1_cor_2_6_e_linear_independent generic_macQ_macT m)
    (span_E_eq_top generic_macQ_macT m).ge

/-- A coordinate of the interpolation basis on the basis elements. -/
theorem interpolationBasis_eval (α β : Fin n → ℕ) :
    (interpolationBasis n).coord α (E macQ macT β) = if β = α then 1 else 0 := by
  have h : interpolationBasis n β = E macQ macT β := Module.Basis.mk_apply _ _ _
  rw [← h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The coordinate of index `α` vanishes below its degree. -/
theorem interpolationBasis_lower (α : Fin n → ℕ) {f : Alphabet n}
    (hf : f.totalDegree < size α) : (interpolationBasis n).coord α f = 0 := by
  obtain ⟨d, hd, hd'⟩ : ∃ d, f.totalDegree ≤ d ∧ d < size α := ⟨_, le_rfl, hf⟩
  have hs := mem_span_E generic_macQ_macT hd
  clear hf hd
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β,hβ,rfl⟩ := hx
    have hne : β ≠ α := fun he => hd'.not_ge (he ▸ (show size β ≤ d from hβ))
    rw [interpolationBasis_eval, ite_eq_right hne]
  | zero => exact map_zero _
  | add _ _ _ _ h g => rw [map_add, h, g, zero_add]
  | smul _ _ _ h => rw [map_smul, h, smul_zero]

/-- Restrict the interpolation coordinate to the degree of its label. -/
def orderedCoordinate (α : Fin n → ℕ) : Alphabet n →ₗ[QQt] QQt :=
  (interpolationBasis n).coord α ∘ₗ homogeneousComponent (size α)

/-- The projection to top degree does not change a coordinate of that degree. -/
theorem orderedCoordinate_eq (α : Fin n → ℕ) {f : Alphabet n} (hf : f.totalDegree ≤ size α) :
    orderedCoordinate α f = (interpolationBasis n).coord α f := by
  by_cases h : f.totalDegree < size α
  · rw [orderedCoordinate, LinearMap.comp_apply, homogeneousComponent_eq_zero _ _ h,
      map_zero, interpolationBasis_lower α h]
  have he := le_antisymm hf (not_lt.mp h)
  conv_rhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, he, sum_eq_single (size α)]
  · rfl
  · intro i hi hne
    by_cases hz : homogeneousComponent i f = 0
    · rw [hz, map_zero]
    apply interpolationBasis_lower
    rw [(homogeneousComponent_isHomogeneous i f).totalDegree hz]
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hi)) hne
  · simp

/-- The interpolation coordinate is an eigenfunctional for the inverse
operators on the full polynomial ring. -/
theorem orderedCoordinate_spectrum (α : Fin n → ℕ) : HasSpectrum α (orderedCoordinate α) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    intro i f
    have hg := generic_macQ_macT
    have h : ∀ g : Alphabet (m+1), g.totalDegree ≤ size α →
        orderedCoordinate α (xiInv macQ macT m i g) =
          (bar macQ macT α i)⁻¹ * orderedCoordinate α g := by
      intro g hd
      have hs := mem_span_E hg hd
      clear hd
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β,hβ,rfl⟩ := hx
        have he := (totalDegree_E_le hg β).trans (show size β ≤ size α from hβ)
        rw [orderedCoordinate_eq α he, interpolationBasis_eval, orderedCoordinate,
          LinearMap.comp_apply, homogeneousComponent_map_of_isHomogeneous _
            (fun _ _ => isHomogeneous_xiInv macQ macT i), ← homogeneousComponent_Xi hg i he,
          knop_q_alg_9603028v1_thm_3_6_xi_eigen hg, map_smul, map_smul, smul_eq_mul]
        change _ * orderedCoordinate α _ = _
        rw [orderedCoordinate_eq α he, interpolationBasis_eval]
        split_ifs with h
        · subst β; rfl
        · simp
      | zero => simp
      | add _ _ _ _ h k => rw [map_add, map_add, map_add, h, k, mul_add]
      | smul c _ _ h => rw [map_smul, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, mul_left_comm]
    let g := homogeneousComponent (size α) f
    have hg' : g.totalDegree ≤ size α := by
      by_cases hz : g = 0
      · simp [hz]
      exact ((homogeneousComponent_isHomogeneous _ f).totalDegree hz).le
    have he := h g hg'
    unfold orderedCoordinate at he ⊢
    simp only [LinearMap.comp_apply, orderedInv,
      homogeneousComponent_map_of_isHomogeneous _ (fun _ _ => isHomogeneous_xiInv macQ macT i)] at he ⊢
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ f)] at he
    exact he

/-- Top components of the interpolation polynomials determine any linear functional. -/
theorem ext_top_E {L M : Alphabet n →ₗ[QQt] QQt}
    (h : ∀ β : Fin n → ℕ, L (homogeneousComponent (size β) (E macQ macT β)) =
      M (homogeneousComponent (size β) (E macQ macT β))) : L = M := by
  apply LinearMap.ext
  intro f
  have he (d : ℕ) : L (homogeneousComponent d f) = M (homogeneousComponent d f) := by
    let g := homogeneousComponent d f
    have hd : g.totalDegree ≤ d := by
      by_cases hz : g = 0
      · simp [hz]
      exact ((homogeneousComponent_isHomogeneous d f).totalDegree hz).le
    suffices L (homogeneousComponent d g) = M (homogeneousComponent d g) by
      rwa [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d f)] at this
    have hs := mem_span_E generic_macQ_macT hd
    clear hd
    clear_value g
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β,hβ,rfl⟩ := hx
      rcases (show size β ≤ d from hβ).eq_or_lt with e|e
      · rw [← e, h]
      rw [homogeneousComponent_eq_zero _ _ ((totalDegree_E_le generic_macQ_macT _).trans_lt e),
        map_zero, map_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, map_add, map_add, a, b]
    | smul _ _ _ a => rw [map_smul, map_smul, map_smul, a]
  rw [← sum_homogeneousComponent f, map_sum, map_sum]
  exact sum_congr rfl fun d _ => he d

/-- Distinct Knop points separate the top components, including across degrees. -/
theorem HasSpectrum.off_diagonal {α : Fin n → ℕ} {L : Alphabet n →ₗ[QQt] QQt}
    (h : HasSpectrum α L) {β : Fin n → ℕ} (hne : β ≠ α) :
    L (homogeneousComponent (size β) (E macQ macT β)) = 0 := by
  cases n with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ m =>
    by_contra hz
    apply hne
    apply bar_injective generic_macQ_macT
    funext i
    apply inv_injective
    apply mul_right_cancel₀ hz
    rw [← h, orderedInv, ← homogeneousComponent_Xi generic_macQ_macT i
      (totalDegree_E_le generic_macQ_macT β),
      knop_q_alg_9603028v1_thm_3_6_xi_eigen generic_macQ_macT, map_smul, map_smul, smul_eq_mul]

/-- A functional of ordered spectrum is zero if it kills the symmetric
polynomials. Only the interpolation polynomial of the sorted label is
needed for this test. -/
theorem HasSpectrum.zero_of_symmetric {α : Fin n → ℕ} {L : Alphabet n →ₗ[QQt] QQt}
    (h : HasSpectrum α L) (ha : Antitone α) (hs : ∀ f : Alphabet n, f.IsSymmetric → L f = 0) :
    L = 0 := by
  apply ext_top_E
  intro β
  rw [LinearMap.zero_apply]
  by_cases hne : β ≠ α
  · exact h.off_diagonal hne
  rw [not_ne_iff.mp hne]
  have hg := generic_macQ_macT
  have h0 := hs _ (isSymmetric_homogeneousComponent (isSymmetric_P hg α) (size α))
  have he := eq_sum_E_of_mem_orbitSpace hg (P_mem_orbitSpace hg α)
  rw [he, map_sum, map_sum, sum_eq_single α] at h0
  · rw [map_smul, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (div_ne_zero (eval_P_self_ne_zero hg ha) (eval_E_self_ne_zero hg α))
  · intro γ hγ hga
    rw [map_smul, map_smul, ← size_eq_of_inOrbit (mem_orbitFin.mp hγ),
      h.off_diagonal hga, smul_zero]
  · exact fun hnot => (hnot (mem_orbitFin.mpr ⟨Equiv.refl _, rfl⟩)).elim

/-- On symmetric Macdonald polynomials the sum of inverse operators
distinguishes the partition label, including labels padded by zeros. -/
theorem HasSpectrum.symmetric_zero_of_orbit {P : YoungDiagram → SymFun QQt}
    (hp : IsMacdonaldP macQ macT P) {θ ρ : YoungDiagram} {α : Fin n → ℕ}
    {L : Alphabet n →ₗ[QQt] QQt} (h : HasSpectrum α L) (ho : InOrbit (ydFun n θ) α)
    (ht : θ.length ≤ n) (hr : ρ.length ≤ n) (hne : ρ ≠ θ) :
    L (toPoly n (P ρ)) = 0 := by
  have hdiff := macEigen_inv_ne_of_length_le hr ht hne
  cases n with
  | zero => exact (hdiff (by simp [macEigen])).elim
  | succ m =>
    have hs : ∑ i, (bar macQ macT α i)⁻¹ =
        macT^m * macEigen macQ⁻¹ macT⁻¹ (m+1) θ := by
      rw [bar_eq_bar_sortC _ _ α, sortC_eq_of_inOrbit ho, sortC_of_antitone (antitone_ydFun _ _)]
      refine (Equiv.sum_comp (kPerm α) (fun i => (bar macQ macT (ydFun (m+1) θ) i)⁻¹)).trans ?_
      rw [macEigen, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hi := Nat.lt_succ_iff.mp i.isLt
      rw [bar_of_antitone _ _ (antitone_ydFun _ _), zpow_neg, zpow_natCast,
        mul_inv, inv_inv, inv_pow, inv_pow, Nat.add_sub_cancel,
        show macT^m = macT^(m-i.val) * macT^i.val by rw [← pow_add, Nat.sub_add_cancel hi]]
      simp only [ydFun]
      have ht' := _root_.macT_ne_zero
      field_simp
    have he := congrArg L (sum_xiInv_of_isSymmetric (q := macQ) _root_.macT_ne_zero
      (toPoly_isSymmetric (m+1) (P ρ)))
    rw [map_sum, macD_toPoly_P_inv macdonald1995_vi_eq_4_15_d1_eigenvalue_holds hp hr,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
    have h' : ∀ i f, L (xiInv macQ macT m i f) =
        (bar macQ macT α i)⁻¹ * L f := h
    simp_rw [h'] at he
    rw [← sum_mul, hs, mul_assoc] at he
    exact (mul_eq_mul_right_iff.mp
      (mul_left_cancel₀ (pow_ne_zero _ _root_.macT_ne_zero) he.symm)).resolve_left hdiff

/-- The sorted label gives zero on every other monic polynomial. -/
theorem HasSpectrum.symmetric_zero {P : YoungDiagram → SymFun QQt}
    (hp : IsMacdonaldP macQ macT P) {θ ρ : YoungDiagram}
    {L : Alphabet n →ₗ[QQt] QQt} (h : HasSpectrum (ydFun n θ) L)
    (ht : θ.length ≤ n) (hr : ρ.length ≤ n) (hne : ρ ≠ θ) :
    L (toPoly n (P ρ)) = 0 :=
  h.symmetric_zero_of_orbit hp ⟨Equiv.refl _,rfl⟩ ht hr hne

/-- Tests on the finite monic family suffice to force vanishing on
all symmetric polynomials by stable lifting. -/
theorem zero_on_symmetric_of_monic {P : YoungDiagram → SymFun QQt}
    (hp : IsMacdonaldP macQ macT P) {L : Alphabet n →ₗ[QQt] QQt}
    (h : ∀ ρ : YoungDiagram, ρ.length ≤ n → L (toPoly n (P ρ)) = 0)
    (f : Alphabet n) (hf : f.IsSymmetric) : L f = 0 := by
  obtain ⟨g,rfl⟩ := stable_lift hf
  clear hf
  induction macJ_span hp (show g ∈ (⊤ : Submodule QQt (SymFun QQt)) from trivial)
      using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ,rfl⟩ := hx
    rw [macJ, map_smul, map_smul]
    rcases le_or_gt ρ.length n with hr|hr
    · rw [h ρ hr, smul_zero]
    rw [macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp hr, map_zero, smul_zero]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ a b => rw [map_add, map_add, a, b, zero_add]
  | smul _ _ _ a => rw [map_smul, map_smul, a, smul_zero]

variable {P : YoungDiagram → SymFun QQt} {lam : YoungDiagram}

/-- Existence and uniqueness for the normalized identity-order functional
of `marker_row.md` (1), with the integral factor restored. -/
theorem existsUnique_ordered (hp : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    ∃! L, IsOrdered P lam L := by
  let θ := shortened lam
  let α := ydFun lam.length θ
  let L := orderedCoordinate α
  have hL : HasSpectrum α L := orderedCoordinate_spectrum α
  have ht : θ.length ≤ lam.length := shortened_length lam
  have hn : L (toPoly lam.length (P θ)) ≠ 0 := by
    intro hz
    have h0 : L = 0 := hL.zero_of_symmetric (antitone_ydFun _ θ)
      (zero_on_symmetric_of_monic hp (by
        intro ρ hr
        by_cases he : ρ = θ
        · rwa [he]
        exact hL.symmetric_zero hp ht hr he))
    have he := DFunLike.congr_fun h0 (E macQ macT α)
    rw [show L = orderedCoordinate α from rfl, orderedCoordinate_eq α
      (totalDegree_E_le generic_macQ_macT α), interpolationBasis_eval,
      LinearMap.zero_apply] at he
    simp at he
  let c := macForm macQ macT (P θ) (macJ macQ macT P θ) / L (toPoly lam.length (P θ))
  have hc : IsOrdered P lam (c • L) := by
    constructor
    · intro i f
      simp only [LinearMap.smul_apply, smul_eq_mul, hL i f]
      exact mul_left_comm _ _ _
    intro ρ hr
    rw [LinearMap.smul_apply, smul_eq_mul]
    by_cases he : ρ = θ
    · rw [he]
      exact div_mul_cancel₀ _ hn
    rw [hL.symmetric_zero hp ht hr he, mul_zero]
    have ho := macJ_orthogonal hp he
    rw [macJ, macForm_smul_left] at ho
    exact ((mul_eq_zero.mp ho).resolve_left (macC_ne_zero _)).symm
  refine ⟨_, hc, fun M hM => sub_eq_zero.mp ?_⟩
  have hs : HasSpectrum α (M - c • L) := by
    intro i f
    rw [LinearMap.sub_apply, hM.1, hc.1, LinearMap.sub_apply, mul_sub]
  apply hs.zero_of_symmetric (antitone_ydFun _ θ)
  exact zero_on_symmetric_of_monic hp fun ρ hr => by
    rw [LinearMap.sub_apply, hM.2 ρ hr, hc.2 ρ hr, sub_self]

/-- The ordered functional for the shortened output in its original alphabet. -/
def orderedFunctional (hp : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    Alphabet lam.length →ₗ[QQt] QQt :=
  (existsUnique_ordered hp lam).exists.choose

/-- The chosen functional satisfies both the inverse spectrum and the normalization. -/
theorem orderedFunctional_spec (hp : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    IsOrdered P lam (orderedFunctional hp lam) :=
  (existsUnique_ordered hp lam).exists.choose_spec

end SymFun.ColumnSplit
