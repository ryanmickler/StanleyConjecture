import StanleyConj.ShiftedAssignment
import StanleyConj.ShiftedSchurCut
import StanleyConj.ShiftedNormalization
import StanleyConj.MaxFillCancel

/-!
# The shifted strong Stanley conjecture

For shifted Schur multiplicity one, the norm-cleared shifted Jack
coefficient is a product of one hook per cell. The output size counts
the upper hooks and the sum of the input sizes counts the lower hooks.
See §4 of `notes/shifted_jack/shifted_strong_stanley.md` (12 December 2026) for
the restoration step.
-/

open SymFun YoungDiagram StanleyDiagram HookState Finset
open UnionCorr UnionCorr.StanleySmooth

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}
variable {t j : ℕ} {b : ℕ × ℕ}

/-- Extend an assignment on the reduced shape by a chosen corner state.
Values off the enlarged shape never enter the product. -/
def extend (η : YoungDiagram) (s : η.cells → HookState) (u : HookState)
    (c : ℕ × ℕ) : HookState :=
  if h : c ∈ η.cells then s ⟨c,h⟩ else u

/-- The extension preserves every old state. -/
theorem extend_old (s : η.cells → HookState) (u : HookState) (c : η.cells) :
    extend η s u c.val = s c := dif_pos c.property

/-- At a restored corner the lower count increases by one exactly when
the new state is lower. -/
theorem extend_count (m : Cut μ η b) (s : η.cells → HookState) (u : HookState) :
    numL (fun c : μ.cells => extend η s u c.val) = (if u = L then 1 else 0) + numL s := by
  have h : numL s = numL (fun c : η.cells => extend η s u c.val) := by
    simp only [extend_old]
  rw [h,MaxFill.numL_coe,MaxFill.numL_coe,card_filter,card_filter,← m.insert,
    sum_insert m.absent,show extend η s u b = u from dif_neg m.absent]

/-- For one factor the old product is multiplied by the corner hook
and the ratio of the two prescribed products along the row and column. -/
theorem extend_product (m : Cut μ η b) (s : η.cells → HookState) (u w : HookState)
    (hf : Fits w b η (extend η s u)) :
    (∏ c : μ.cells, jackHook α (extend η s u c.val) μ c.val) =
      jackHook α u μ b * (cross w b μ / cross w b η) *
        ∏ c : η.cells, jackHook α (s c) η c.val := by
  rw [prod_coe_sort μ.cells (fun c => jackHook α (extend η s u c) μ c),hook_restore m hf,
    show extend η s u b = u from dif_neg m.absent,
    ← prod_coe_sort η.cells (fun c => jackHook α (extend η s u c) η c)]
  simp only [extend_old]

/-- Restore the common corner with lower hooks in the two inputs and
an upper hook in the output. The old output states are effective states. -/
def restore (μ ν lam : YoungDiagram) (D : StanleyDiagram η β γ) : StanleyDiagram μ ν lam :=
  (fun c => extend η D.1 L c.val,
   fun c => extend β D.2.1 L c.val,
   fun c => extend γ (flipLam D).2.2 U c.val)

/-- A weight-zero diagram acquires exactly the counts in the shifted
conjecture when the corner is restored at defect one. -/
theorem restore_counts (m : Cut μ η b) (n : Cut ν β b) (l : Cut lam γ b)
    (hd : μ.size + ν.size = lam.size+1) {D : StanleyDiagram η β γ} (hw : weight D = 0) :
    let s := restore μ ν lam D
    numU s.1 + numU s.2.1 + numU s.2.2 = lam.size ∧
      numL s.1 + numL s.2.1 + numL s.2.2 = μ.size + ν.size := by
  let s := restore μ ν lam D
  have hm : numU s.1 + numL s.1 = μ.size := numU_add_numL _
  have hn : numU s.2.1 + numL s.2.1 = ν.size := numU_add_numL _
  have hl : numU s.2.2 + numL s.2.2 = lam.size := numU_add_numL _
  have hγ : numU D.2.2 + numL D.2.2 = γ.size := numU_add_numL _
  have he : numL s.1 + numL s.2.1 + numL s.2.2 = μ.size + ν.size := by
    simp only [s,restore,flipLam,extend_count m,extend_count n,extend_count l,numL_flip,
      if_true,reduceCtorEq,if_false]
    unfold weight at hw
    have := l.size
    omega
  exact ⟨by change numU s.1 + numU s.2.1 + numU s.2.2 = lam.size; omega,he⟩

/-- At a common removable box in defect one, an ordinary multiplicity-one
diagram can be chosen so that its restoration gives the shifted product. -/
theorem restore_exists (hP : IsJackP α P) (m : Cut μ η b) (n : Cut ν β b)
    (l : Cut lam γ b) (hd : μ.size + ν.size = lam.size+1)
    (hc : _root_.lrCoeff η β γ = 1) :
    ∃ D : StanleyDiagram η β γ, weight D = 0 ∧
      pairing P μ ν lam = stanleyProduct (jackHook α) (restore μ ν lam D) := by
  rcases b with ⟨t,j⟩
  obtain ⟨D,hu,hl,hw,hj,-⟩ := Incidence.simultaneous
    (T := ⟨η,β,γ⟩) hc m.after n.after l.after
  refine ⟨D,hw,?_⟩
  have h₁ : Fits U (t,j) η (extend η D.1 L) := by
    intro c h
    rw [show extend η D.1 L c = D.1 ⟨c,h⟩ from dif_pos h]
    exact ⟨fun e => hu (.inl ⟨c,h⟩) e,fun e => hl (.inl ⟨c,h⟩) e⟩
  have h₂ : Fits U (t,j) β (extend β D.2.1 L) := by
    intro c h
    rw [show extend β D.2.1 L c = D.2.1 ⟨c,h⟩ from dif_pos h]
    exact ⟨fun e => hu (.inr (.inl ⟨c,h⟩)) e,fun e => hl (.inr (.inl ⟨c,h⟩)) e⟩
  have h₃ : Fits L (t,j) γ (extend γ (flipLam D).2.2 U) := by
    intro c h
    rw [show extend γ (flipLam D).2.2 U c = (flipLam D).2.2 ⟨c,h⟩ from dif_pos h]
    exact ⟨fun e => hl (.inr (.inr ⟨c,h⟩)) e,fun e => hu (.inr (.inr ⟨c,h⟩)) e⟩
  have hj' : jackPair α P η β γ = value (jackHook α) D := hj P hP
  rw [pairing_common_corner hP m n l hd,hj']
  unfold stanleyProduct restore
  dsimp only
  rw [extend_product m _ _ _ h₁,extend_product n _ _ _ h₂,extend_product l _ _ _ h₃,
    show jackHook α L μ (t,j) = 1 from m.corner.hooks.2,
    show jackHook α L ν (t,j) = 1 from n.corner.hooks.2,
    show jackHook α U lam (t,j) = α from l.corner.hooks.1]
  simp only [value,flipLam]
  field_simp [cross_ne]

/-- P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3, §4, Conjecture 4.1, p. 23](https://arxiv.org/pdf/2309.13870v3#page=23).
The hypothesis is multiplicity one for monic shifted Schur functions,
computed by Molev's Corollary 3.3. The symmetric change of basis divides
by the two input lower hook products H_μ H_ν. The display immediately
above the conjecture repeats H_μ. The conclusion uses the norm-cleared
shifted pairing, with one actual upper or lower hook at every cell. -/
def alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley : Prop :=
  ∀ P : YoungDiagram → SymFun K, IsJackP α P →
    ∀ μ ν lam : YoungDiagram, Molev.shiftedLR μ ν lam = 1 →
      ∃ s : StanleyDiagram μ ν lam,
        pairing P μ ν lam = stanleyProduct (jackHook α) s ∧
        numU s.1 + numU s.2.1 + numU s.2.2 = lam.size ∧
        numL s.1 + numL s.2.1 + numL s.2.2 = μ.size + ν.size

/-- The shifted strong Stanley conjecture in the monic normalization.
In top degree apply Stanley 8.5. In positive defect delete the unique
common corner, prescribe the affected row and column simultaneously,
then restore the corner with two lower hooks and an upper hook. -/
theorem alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley_holds :
    alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley := by
  intro P hP μ ν lam hc
  rcases Molev.defect hc with hd | hd
  · have he : _root_.lrCoeff μ ν lam = 1 := by rw [← Molev.top_eq hd,hc,Int.cast_one]
    rw [pairing_eq_jackPair hP hd,hd]
    exact stanley1989_conj_8_5_c1_hook_product_holds P hP μ ν lam he
  · obtain ⟨-,b,η,β,γ,m,n,l,he⟩ := (Molev.strict_iff
      (show lam.size < μ.size + ν.size by omega)).mp hc
    obtain ⟨D,hw,hs⟩ := restore_exists hP m n l hd he
    exact ⟨restore μ ν lam D,hs,restore_counts m n l hd hw⟩

end ShiftedJack
