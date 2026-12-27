import StanleyConj.MacdonaldSchubertCoefficient

/-!
# An orbit test for vanishing before the shuffle

For each fixed block size we can test the single polynomial `D` of
`bottom_positions.md` (17 December 2026, version `585b6fbf46c8`), (6),
against the interpolation coordinates of the shortened output orbit.
The test is sufficient for all individual zeros at this size. No
assumption about the signs or the sum of the contributions is used.
-/

noncomputable section
open MvPolynomial KnopInterp KnopTopPart
namespace SymFun.ColumnSplit

variable {n : ℕ}

/-- A coordinate evaluated on a top part is a Kronecker delta. -/
theorem orderedCoordinate_top (α β : Fin n → ℕ) :
    orderedCoordinate α (homogeneousComponent (size β) (E macQ macT β)) =
      if β = α then 1 else 0 := by
  by_cases he : β = α
  · subst β
    have hf : ∀ g : Alphabet n, orderedCoordinate α (homogeneousComponent (size α) g) =
        orderedCoordinate α g := by
      intro g
      rw [orderedCoordinate, LinearMap.comp_apply, LinearMap.comp_apply,
        homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ g)]
    rw [hf, orderedCoordinate_eq α (totalDegree_E_le generic_macQ_macT α),
      interpolationBasis_eval]
  rw [(orderedCoordinate_spectrum α).off_diagonal he, ite_eq_right he]

/-- The ordered joint eigenspace in the dual has dimension at most one.
This does not require a sorted label or a symmetric normalization. -/
theorem HasSpectrum.eq_smul {α : Fin n → ℕ} {L : Alphabet n →ₗ[QQt] QQt}
    (h : HasSpectrum α L) :
    L = L (homogeneousComponent (size α) (E macQ macT α)) • orderedCoordinate α := by
  apply ext_top_E
  intro β
  rw [LinearMap.smul_apply, orderedCoordinate_top]
  split_ifs with he
  · subst β
    exact (mul_one _).symm
  rw [h.off_diagonal he, smul_zero]

/-- Scaling the dual coordinate by the diagonal interpolation value
identifies it with point evaluation on the top of a single orbit space. -/
def scaledCoordinate (α : Fin n → ℕ) : Alphabet n →ₗ[QQt] QQt :=
  eval (bar macQ macT α) (E macQ macT α) • orderedCoordinate α

/-- The evaluation formula holds on every orbit of the same degree,
not merely on the orbit of the coordinate. -/
theorem scaledCoordinate_eval {α β : Fin n → ℕ} (hs : size α = size β)
    {f : Alphabet n} (hf : f ∈ orbitSpace macQ macT β) :
    scaledCoordinate α (homogeneousComponent (size β) f) = eval (bar macQ macT α) f := by
  have hg := generic_macQ_macT
  rw [eq_sum_E_of_mem_orbitSpace hg hf, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have he := size_eq_of_inOrbit (mem_orbitFin.mp hγ)
  rw [map_smul, map_smul, eval_smul', smul_eq_mul, ← he, scaledCoordinate,
    LinearMap.smul_apply, orderedCoordinate_top, smul_eq_mul]
  by_cases h : γ = α
  · subst γ; simp
  rw [ite_eq_right h, mul_zero, eval_E_eq_zero hg (hs.trans he.symm).le (Ne.symm h)]

/-- The adjacent exchange on scaled top coordinates involves only the
original label and its adjacent swap, even on inhomogeneous inputs. -/
theorem scaledCoordinate_exchange (α : Fin (n+1) → ℕ) (i : Fin n) :
    ∃ a b : QQt, scaledCoordinate α ∘ₗ heckeBar macT i =
      a • scaledCoordinate α + b • scaledCoordinate (α ∘ Equiv.swap i.castSucc i.succ) := by
  have hg := generic_macQ_macT
  obtain ⟨a,b,hab⟩ := knop_q_alg_9603028v1_lem_3_1_hecke_bar_eval hg α i
  refine ⟨a,b,ext_top_E ?_⟩
  intro β
  have hb : E macQ macT β ∈ orbitSpace macQ macT β :=
    E_mem_orbitSpace hg ⟨Equiv.refl _,rfl⟩
  have hs := size_comp_perm α (Equiv.swap i.castSucc i.succ)
  rw [LinearMap.comp_apply, ← homogeneousComponent_map_of_isHomogeneous _
    (fun _ _ => isHomogeneous_heckeBar macT i), LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]
  by_cases hd : size α = size β
  · rw [scaledCoordinate_eval hd (heckeBar_mem_orbitSpace hg i hb),
      scaledCoordinate_eval hd hb, scaledCoordinate_eval (hs.trans hd) hb, hab]
    rfl
  have hzero (γ : Fin (n+1) → ℕ) (hγ : size γ = size α) (f : Alphabet (n+1)) :
      scaledCoordinate γ (homogeneousComponent (size β) f) = 0 := by
    rw [scaledCoordinate, LinearMap.smul_apply, orderedCoordinate, LinearMap.comp_apply,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        (homogeneousComponent_isHomogeneous (size β) f)),
      ite_eq_right (show size γ ≠ size β by rwa [hγ]), map_zero, smul_zero]
  rw [hzero α rfl, hzero α rfl, hzero _ hs, smul_zero, smul_zero, zero_add]

/-- The shortened orbit gives a finite system of linear equations. -/
def OrbitZero (α : Fin n → ℕ) (f : Alphabet n) : Prop :=
  ∀ β, InOrbit α β → scaledCoordinate β f = 0

/-- A single adjacent Hecke operator preserves the orbit test. -/
theorem OrbitZero.hecke {α : Fin n → ℕ} {f : Alphabet n} (h : OrbitZero α f) (i : ℕ) :
    OrbitZero α (positionHecke n i f) := by
  intro β hb
  cases n with
  | zero => exact h β hb
  | succ m =>
    rw [positionHecke, LinearMap.smul_apply, map_smul, heckeBarN]
    split
    · rename_i hi
      let r : Fin m := ⟨i,hi⟩
      obtain ⟨a,b,he⟩ := scaledCoordinate_exchange β r
      rw [← LinearMap.comp_apply, he, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, h β hb, h _ (hb.comp_perm _), smul_zero, smul_zero,
        zero_add, smul_zero]
    exact smul_eq_zero_of_right _ (h β hb)

/-- All the shuffle words preserve the orbit test. -/
theorem OrbitZero.word {α : Fin n → ℕ} {f : Alphabet n} (h : OrbitZero α f)
    (I : Finset (Fin n)) (m : ℕ) : OrbitZero α (positionWord I m f) := by
  have hl {g : Alphabet n} (hg : OrbitZero α g) (l : List ℕ) :
      OrbitZero α ((l.map (positionHecke n)).prod g) := by
    induction l with
    | nil => exact hg
    | cons i l ih => exact ih.hecke i
  induction m generalizing f with
  | zero => exact h
  | succ m ih =>
    rw [positionWord]
    split
    · rw [Module.End.mul_apply]
      exact ih (hl h _)
    exact ih h

/-- A single vanishing test at `D` suffices before any position shuffle.
Whether the test holds for a given unsupported triple is a separate question. -/
theorem schubertCoefficient_zero_of_orbitZero {P : YoungDiagram → SymFun QQt}
    (hp : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram} {S : Finset (Fin lam.length)}
    (h : OrbitZero (ydFun lam.length (shortened lam))
      (positionPolynomial hp μ ν lam.length Sᶜ.card)) :
    schubertCoefficient hp μ ν lam S = 0 := by
  let α := ydFun lam.length (shortened lam)
  have hs : HasSpectrum α (orderedFunctional hp lam) := (orderedFunctional_spec hp lam).1
  have hz := h.word Sᶜ lam.length α ⟨Equiv.refl _,rfl⟩
  rw [scaledCoordinate, LinearMap.smul_apply, smul_eq_mul] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left (eval_E_self_ne_zero generic_macQ_macT α)
  rw [schubertCoefficient, hs.eq_smul, LinearMap.smul_apply, h0, smul_zero, mul_zero]

end SymFun.ColumnSplit
