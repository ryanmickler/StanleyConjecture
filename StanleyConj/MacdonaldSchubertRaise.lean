import StanleyConj.MacdonaldSchubertPrefix

/-!
# Raising on the ordered orbit

For the vertical step of *Individual Schubert contributions for a hook
input* (unpublished), "Positions and support" (23 December 2026), we use
the top part of Knop's raising
operator. The normalized interpolation identity is Knop,
*Symmetric and non-symmetric quantum Capelli polynomials*,
arXiv:q-alg/9603028v1, Corollary 2.5, with the scalar corrected in
`KnopInterp.knop_q_alg_9603028v1_cor_2_5_e_eq_phi_e_star`.
-/

noncomputable section
open Finset MvPolynomial KnopInterp KnopTopPart
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- The Knop basis in top degree. -/
def topE (α : Fin n → ℕ) : Alphabet n :=
  homogeneousComponent (size α) (E macQ macT α)

/-- The homogeneous raising operator increments the first label and
moves it to the end. -/
def raiseOp (n : ℕ) : Module.End QQt (Alphabet (n+1)) :=
  LinearMap.mulLeft QQt (X (Fin.last n)) ∘ₗ (delta macQ n).toLinearMap

/-- Raising sends each top component to the top component of the
successor, up to a nonzero scalar. -/
theorem topE_unstar (β : Fin (n+1) → ℕ) :
    topE (unstar β) = macQ^(β 0) • raiseOp n (topE β) := by
  have hg := generic_macQ_macT
  have hs := size_star (unstar_last β)
  rw [star_unstar] at hs
  have hd := (totalDegree_delta_le macQ (E macQ macT β)).trans (totalDegree_E_le hg β)
  have he := knop_q_alg_9603028v1_cor_2_5_e_eq_phi_e_star hg (unstar_last β)
  rw [star_unstar, show unstar β (Fin.last n) - 1 = β 0 by simp [unstar]] at he
  rw [topE, he, ← hs, map_smul, phi_apply, sub_mul, map_sub, homogeneousComponent_C_mul,
    homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le hd), mul_zero, sub_zero,
    Nat.add_comm (size β) 1, Geo.JackPoly.homogeneousComponent_mul_left (isHomogeneous_X _ _)]
  exact congrArg (fun p : Alphabet (n+1) => macQ^(β 0) • (X (Fin.last n) * p))
    (homogeneousComponent_map_of_isHomogeneous (delta macQ n).toLinearMap
      (fun _ _ => isHomogeneous_delta macQ) _ _)

/-- An iterated raise is supported at a single explicitly rotated label. -/
theorem topE_iterate (β : Fin (n+1) → ℕ) (j : ℕ) :
    ∃ c : QQt, (raiseOp n ^ j) (topE β) = c • topE (unstar^[j] β) := by
  induction j with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c / macQ^(unstar^[j] β 0), ?_⟩
    rw [pow_succ', Module.End.mul_apply, hc, map_smul, Function.iterate_succ_apply',
      topE_unstar, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ _root_.macQ_ne_zero)]

/-- Detect a nonzero ordered coordinate after a linear operation by an
input basis vector with nonzero coefficient. No finite-dimensional
assumption on the polynomial algebra is needed. -/
theorem exists_topE {α : Fin n → ℕ} {p : Alphabet n}
    (T : Module.End QQt (Alphabet n)) (h : ¬ OrbitZero α (T p)) :
    ∃ β, orderedCoordinate β p ≠ 0 ∧ ¬ OrbitZero α (T (topE β)) := by
  classical
  have aux (d : ℕ) :
      homogeneousComponent d p =
        ∑ β ∈ ((interpolationBasis n).repr (homogeneousComponent d p)).support,
          if size β = d then orderedCoordinate β p • topE β else 0 := by
    let b := interpolationBasis n
    let g := homogeneousComponent d p
    have hd : g.totalDegree ≤ d := by
      by_cases hz : g = 0
      · simp [hz]
      exact ((homogeneousComponent_isHomogeneous d p).totalDegree hz).le
    have hb (β : Fin n → ℕ) (hβ : β ∈ (b.repr g).support) : size β ≤ d := by
      by_contra! he
      exact (Finsupp.mem_support_iff.mp hβ) (interpolationBasis_lower β (hd.trans_lt he))
    have ht := congrArg (homogeneousComponent d) (b.linearCombination_repr g).symm
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d p),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at ht
    refine ht.trans (sum_congr rfl fun β hβ => ?_)
    rw [map_smul, show b β = E macQ macT β from Module.Basis.mk_apply _ _ _]
    rcases (hb β hβ).eq_or_lt with he|he
    · unfold g
      rw [ite_eq_left he, ← he]; rfl
    · rw [homogeneousComponent_eq_zero _ _ ((totalDegree_E_le generic_macQ_macT β).trans_lt he),
        smul_zero, ite_eq_right he.ne]
  by_contra! hn
  apply h
  rw [← sum_homogeneousComponent p, map_sum]
  refine OrbitZero.sum fun d _ => ?_
  rw [aux, map_sum]
  refine OrbitZero.sum fun β _ => ?_
  split
  case isFalse => rw [map_zero]; exact OrbitZero.zero _
  rw [map_smul]
  by_cases he : orderedCoordinate β p = 0
  · rw [he, zero_smul]; exact OrbitZero.zero _
  exact (hn β he).smul _

/-- Inverse rotation is surjective on alphabet polynomials. -/
theorem delta_surjective (n : ℕ) : Function.Surjective (delta macQ n) := by
  let F : Alphabet (n+1) →ₐ[QQt] Alphabet (n+1) :=
    aeval (Fin.snoc (fun i : Fin n => X i.succ) (C macQ * X 0))
  have he : (delta macQ n).comp F = AlgHom.id QQt (Alphabet (n+1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [F, delta]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ _root_.macQ_ne_zero, map_one, one_mul]
    · simp [F, delta]
  exact fun f => ⟨F f, DFunLike.congr_fun he f⟩

/-- The final `j` slots in an alphabet. -/
def tailSlots (n j : ℕ) : Finset (Fin n) := univ.filter (fun i => n ≤ i.val + j)

/-- Raising a suffix determinant gives the next suffix determinant. -/
theorem raise_tail {j : ℕ} (hj : j ≤ n) :
    raiseOp n (∏ i ∈ tailSlots (n+1) j, X i) =
      ∏ i ∈ tailSlots (n+1) (j+1), X i := by
  rw [raiseOp, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    tailSlots, tailSlots, prod_filter, prod_filter, Fin.prod_univ_succ,
    Fin.prod_univ_castSucc (f := fun i : Fin (n+1) =>
      if n+1 ≤ i.val + (j+1) then (X i : Alphabet (n+1)) else 1)]
  rw [ite_eq_right (by simp; omega), one_mul, ite_eq_left (by simp), mul_comm, map_prod]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Fin.val_castSucc, Fin.val_succ, Nat.add_right_comm i.val 1 j]
  split <;> simp [delta] <;> omega

/-- The suffix determinant times an arbitrary rotated polynomial is
exactly the iterated raising operator. -/
theorem raise_pow {j : ℕ} (hj : j ≤ n+1) (p : Alphabet (n+1)) :
    (raiseOp n ^ j) p =
      (∏ i ∈ tailSlots (n+1) j, X i) * (delta macQ n)^[j] p := by
  induction j with
  | zero =>
    have he : tailSlots (n+1) 0 = ∅ := by ext i; simp [tailSlots]; omega
    simp [he]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), ← raise_tail (by omega : j ≤ n),
      Function.iterate_succ_apply']
    simp only [raiseOp, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, map_mul, mul_assoc]

/-- After `j` raises, a contributing input label is taken to the output
orbit by `j` successive increments of the rotating first part. -/
theorem tail_source {α : Fin (n+1) → ℕ} {j : ℕ} (hj : j ≤ n+1) {p : Alphabet (n+1)}
    (hn : ¬ OrbitZero α ((∏ i ∈ tailSlots (n+1) j, X i) * p)) :
    ∃ β, ¬ OrbitZero β p ∧ InOrbit α (unstar^[j] β) := by
  obtain ⟨g,rfl⟩ := (delta_surjective n).iterate j p
  rw [← raise_pow hj] at hn
  obtain ⟨β,hβ,ht⟩ := exists_topE _ hn
  refine ⟨β, ?_, ?_⟩
  · have he (k : ℕ) : OrbitZero β ((delta macQ n)^[k] g) ↔ OrbitZero β g := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', orbitZero_delta, ih]
    exact fun h => hβ (orbitZero_iff.mp ((he j).mp h) β ⟨Equiv.refl _,rfl⟩)
  · obtain ⟨c,hc⟩ := topE_iterate β j
    rw [hc] at ht
    by_contra h
    apply ht
    apply OrbitZero.smul
    rw [orbitZero_iff]
    intro γ hγ
    rw [topE, orderedCoordinate_top, ite_eq_right (show unstar^[j] β ≠ γ from
      fun he => h (he.symm ▸ hγ))]

end SymFun.ColumnSplit.Schubert
