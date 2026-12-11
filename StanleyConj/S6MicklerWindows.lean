import StanleyConj.S6DirectStanleySum

/-!
# Mickler's seven-parameter Petersen window conjecture

This file states equation `eq:bigequation` of *Hidden structure of Jack
Littlewood–Richardson coefficients* (`arxiv/final.tex`) for the two families
in `eq:7paramwindowronly`. It uses the physical 26-term rule of `eq:generalsolution`,
in the flip description of `eq:721sum`. The hook ratio evaluates to the coefficient
of `J_λ` in `J_μ J_ν`, not the pairing before division by the norm.

The row lengths, marked cells and exterior states follow the window tableaux.
The row gaps `m₁` and `m₂` are named by `eq:hooklengths`: `m₂` is the gap
between the two marked rows of `μ`, and `m₁` is below those rows in English order.
The first family's parameters in `hidden_structure_2/code/family_full.py`
are indexed with those two gaps exchanged. The unmarked grey columns inside
the two common row blocks have no factor in the exterior ratio.
-/

namespace MacStanleySums.C2

open SymFun UnionCorr

/-- The common parameters of the two window families. -/
structure WindowGaps where
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  n1 : ℕ
  n2 : ℕ
  r1 : ℕ

/-- The last parameter is the extra row block `r₂` or the extra column gap `n₄`. -/
inductive WindowBranch where
  | rows (r2 : ℕ)
  | cols (n4 : ℕ)

private def WindowBranch.r2 : WindowBranch → ℕ
  | .rows r => r
  | .cols _ => 0

private def WindowBranch.n4 : WindowBranch → ℕ
  | .rows _ => 0
  | .cols n => n

private theorem sorted_blocks (bs : List (ℕ × ℕ)) (h : (bs.map Prod.fst).SortedGE) :
    (bs.flatMap fun (w, n) => List.replicate n w).SortedGE := by
  induction bs with
  | nil => simp [List.sortedGE_iff_pairwise]
  | cons p ps ih =>
    rcases p with ⟨w, n⟩
    simp only [List.map_cons, List.sortedGE_iff_pairwise, List.pairwise_cons] at h
    simp only [List.flatMap_cons, List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨List.pairwise_replicate_of_refl,
      List.sortedGE_iff_pairwise.mp (ih (List.sortedGE_iff_pairwise.mpr h.2)), ?_⟩
    intro a ha b hb
    obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
    have ha' : a = w := List.eq_of_mem_replicate ha
    have hb' : b = q.1 := List.eq_of_mem_replicate hb
    rw [ha', hb']
    exact h.1 _ (List.mem_map_of_mem hq)

private def diagram (bs : List (ℕ × ℕ)) (h : (bs.map Prod.fst).SortedGE) : YoungDiagram :=
  YoungDiagram.ofRowLens _ (sorted_blocks bs h)

/-- The partitions of the window, in order `μ`, `ν`, `λ`. -/
def windowShape (g : WindowGaps) (b : WindowBranch) : Fin 3 → YoungDiagram :=
  let wide := g.n1 + g.n2 + 2
  let mid := g.n1 + 2
  let short := g.n1 + 1
  let top := wide + b.n4 + 1
  ![diagram [(wide, b.r2 + 1), (mid, g.m2), (short, g.r1 + 1), (1, g.m1)] (by
      simp [List.sortedGE_iff_pairwise, wide, mid, short]; omega),
    diagram [(2 + b.n4, 1), (1, b.r2 + g.r1 + 1 + g.m3)] (by
      simp [List.sortedGE_iff_pairwise]; omega),
    diagram [(top, b.r2 + 1), (mid, g.m2 + g.r1 + 1), (1, g.m1 + g.m3 + 1)] (by
      simp [List.sortedGE_iff_pairwise, top, wide, mid]; omega)]

/-- The cells of the root included in the window, in English row order in each root partition. -/
def windowMarks (g : WindowGaps) (b : WindowBranch) : Fin 3 → List (ℕ × ℕ) :=
  let m := b.r2 + g.m2 + g.r1 + 1
  let l := b.r2 + g.m2 + 1
  ![[(b.r2, 0), (b.r2, g.n1 + 1), (m, 0)],
    [(0, 0), (0, 1), (b.r2 + g.r1 + 1, 0)],
    [(0, 0), (0, g.n1 + 1), (0, g.n1 + g.n2 + b.n4 + 2),
      (l, 0), (l, g.n1 + 1), (l + g.r1 + g.m1 + g.m3 + 1, 0)]]

/-- The exterior `U` factors in the two window tableaux.
A cell in neither this list nor the marked list and in one of the grey columns contributes
no factor. All other unmarked cells have state `L`. -/
def windowUpper (g : WindowGaps) (b : WindowBranch) : Fin 3 → List (ℕ × ℕ) :=
  let upperPair := (List.range g.m2).flatMap fun i =>
    [(b.r2 + 1 + i, 0), (b.r2 + 1 + i, g.n1 + 1)]
  let m := b.r2 + g.m2 + g.r1 + 1
  ![upperPair ++ (List.range g.m1).map (fun i => (m + 1 + i, 0)),
    (List.range g.m3).map (fun i => (b.r2 + g.r1 + 2 + i, 0)),
    upperPair ++ (List.range (g.m1 + g.m3)).map (fun i => (m + 1 + i, 0))]

/-- The exterior cells with a hook factor. Grey cells in the shared row blocks of
`μ` and `λ` are omitted. -/
def windowExterior (g : WindowGaps) (b : WindowBranch) (k : Fin 3) : Finset (ℕ × ℕ) :=
  (windowShape g b k).cells.filter fun c => c ∉ windowMarks g b k ∧
    ¬ (k ≠ 1 ∧ b.r2 < c.1 ∧ c.1 ≤ b.r2 + g.m2 ∧ 0 < c.2 ∧ c.2 ≤ g.n1)

/-- Exterior hook product in one partition. -/
noncomputable def exteriorProduct (g : WindowGaps) (b : WindowBranch) (k : Fin 3) :
    RatFunc ℚ :=
  ∏ c ∈ windowExterior g b k,
    jackHook jackAlpha (if c ∈ windowUpper g b k then .U else .L) (windowShape g b k) c

/-- The hook ratio `F_W` of the exterior of `eq:7paramwindowronly`. -/
noncomputable def windowFactor (g : WindowGaps) (b : WindowBranch) : RatFunc ℚ :=
  exteriorProduct g b 0 * exteriorProduct g b 1 / exteriorProduct g b 2

/-- Hook states at the marked cells of a term, in the order of `windowMarks`. -/
def markedStates (F : List ℕ) (k : Fin 3) : List HookState :=
  (petersenBoxStates k).map fun (b, s) => if b ∈ F then s.flip else s

private noncomputable def markedProduct (g : WindowGaps) (b : WindowBranch)
    (F : List ℕ) (k : Fin 3) : RatFunc ℚ :=
  (((windowMarks g b k).zip (markedStates F k)).map fun (c, s) =>
    jackHook jackAlpha s (windowShape g b k) c).prod

/-- The paper's 26 terms evaluated on the marked cells as a hook ratio. -/
noncomputable def windowPetersenValue (g : WindowGaps) (b : WindowBranch) : RatFunc ℚ :=
  (petersenTerms.map fun (F, d) => (d : RatFunc ℚ) *
    (markedProduct g b F 0 * markedProduct g b F 1 / markedProduct g b F 2)).sum

/-- The identity `F_W [g]_W = g_W` for the specified window. -/
def MicklerWindowAt (g : WindowGaps) (b : WindowBranch) : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    windowFactor g b * windowPetersenValue g b =
      jackPair jackAlpha P (windowShape g b 0) (windowShape g b 1) (windowShape g b 2) /
        jackNorm jackAlpha (windowShape g b 2)

/-- Mickler's conjecture `eq:bigequation`, for the union of the two seven-parameter families.
The all-zero window is proved below. The equality for arbitrary parameters is not proved here. -/
def MicklerPetersenWindowConjecture : Prop :=
  ∀ g : WindowGaps, (∀ r2, MicklerWindowAt g (.rows r2)) ∧
    (∀ n4, MicklerWindowAt g (.cols n4))

/-- The `ν` partition in `W_{12|3}` is the hook `(2, 1^(r₂+r₁+1+m₃))`. -/
theorem windowShape_rows_nu (g : WindowGaps) (r2 : ℕ) :
    windowShape g (.rows r2) 1 = hook21 (r2 + g.r1 + 1 + g.m3) := by
  let k := r2 + g.r1 + 1 + g.m3
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  rw [StairTC.WeightsAux.mem_hook21, YoungDiagram.mem_cells]
  change (i, j) ∈ diagram [(2, 1), (1, k)] (by simp [List.sortedGE_iff_pairwise]) ↔ _
  unfold diagram
  rw [Window.RowsAux.mem_ofRowLens_iff]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  change j < (2 :: List.replicate k 1)[i]?.getD 0 ↔ i ≤ k ∧ j < 2 ∧ (i = 0 ∨ j = 0)
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem?_cons_succ, List.getElem?_replicate, Nat.succ_ne_zero, false_or]
    split <;> simp <;> omega

/-- For all parameters of `W_{12|3}`, the exact conjecture reduces to an identity
of explicit rational functions by double Pieri. This reduction uses no cone or windowing hypothesis. -/
theorem micklerWindow_rows_iff_pieri (g : WindowGaps) (r2 : ℕ) :
    MicklerWindowAt g (.rows r2) ↔
      let mu := windowShape g (.rows r2) 0
      let nu := windowShape g (.rows r2) 1
      let lam := windowShape g (.rows r2) 2
      windowFactor g (.rows r2) * windowPetersenValue g (.rows r2) =
        jackC jackAlpha mu * jackC jackAlpha nu * jackCU jackAlpha lam *
          Hook21.gP (r2 + g.r1 + 1 + g.m3) mu lam / jackNorm jackAlpha lam := by
  dsimp only
  have pair_eq (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P) :=
    Hook21.jackPair_hook21 hP (windowShape g (.rows r2) 0) (windowShape g (.rows r2) 2)
      (r2 + g.r1 + 1 + g.m3)
  simp only [MicklerWindowAt, windowShape_rows_nu]
  constructor
  · intro h
    obtain ⟨P, hP, _⟩ := macdonald1995_vi_sec_10_jack_exists_unique
    simpa only [pair_eq P hP] using h P hP
  · intro h P hP
    simpa only [pair_eq P hP] using h

private def zeroGaps : WindowGaps := ⟨0, 0, 0, 0, 0, 0⟩

private theorem zeroShape_mu : windowShape zeroGaps (.rows 0) 0 = stair 2 :=
  YoungDiagram.ext (by decide)
private theorem zeroShape_nu : windowShape zeroGaps (.rows 0) 1 = stair 2 :=
  YoungDiagram.ext (by decide)
private theorem zeroShape_lam : windowShape zeroGaps (.rows 0) 2 = stair 3 :=
  YoungDiagram.ext (by decide)

private theorem windowFactor_zero : windowFactor zeroGaps (.rows 0) = 1 := by
  have h : ∀ k, windowExterior zeroGaps (.rows 0) k = ∅ := by decide
  simp [windowFactor, exteriorProduct, h]

private theorem markedProduct_zero (F : List ℕ) (k : Fin 3) :
    markedProduct zeroGaps (.rows 0) F k =
      ∏ c ∈ (windowShape zeroGaps (.rows 0) k).cells,
        jackHook jackAlpha (petersenState F k c) (windowShape zeroGaps (.rows 0) k) c := by
  have aux (k : Fin 3) :
      (windowMarks zeroGaps (.rows 0) k).Nodup ∧
      (windowMarks zeroGaps (.rows 0) k).toFinset = (windowShape zeroGaps (.rows 0) k).cells :=
    by decide +revert
  rw [← (aux k).2, List.prod_toFinset _ (aux k).1]
  unfold markedProduct
  fin_cases k <;> rfl

private theorem jackHook_flip_mul (s : HookState) (p : YoungDiagram) (c : ℕ × ℕ) :
    jackHook jackAlpha s.flip p c * jackHook jackAlpha s p c =
      jackUpper jackAlpha p c * jackLower jackAlpha p c := by
  cases s <;> simp [jackHook, mul_comm]

private theorem markedRatio_zero (F : List ℕ) :
    markedProduct zeroGaps (.rows 0) F 0 * markedProduct zeroGaps (.rows 0) F 1 /
        markedProduct zeroGaps (.rows 0) F 2 =
      StanleyDiagram.value (jackHook jackAlpha) (diagOf (petersenState F)) /
        jackNorm jackAlpha (stair 3) := by
  rw [markedProduct_zero, markedProduct_zero, markedProduct_zero]
  rw [zeroShape_mu, zeroShape_nu, zeroShape_lam]
  unfold StanleyDiagram.value diagOf
  dsimp only
  rw [Finset.prod_coe_sort (stair 2).cells
      (fun c => jackHook jackAlpha (petersenState F 0 c) (stair 2) c),
    Finset.prod_coe_sort (stair 2).cells
      (fun c => jackHook jackAlpha (petersenState F 1 c) (stair 2) c),
    Finset.prod_coe_sort (stair 3).cells
      (fun c => jackHook jackAlpha (petersenState F 2 c).flip (stair 3) c)]
  have hb : (∏ c ∈ (stair 3).cells, jackHook jackAlpha (petersenState F 2 c) (stair 3) c) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro c _
    cases petersenState F 2 c with
    | U => exact UnionCorr.GrojProofs.jackUpper_ne_zero _ _
    | L => exact UnionCorr.GrojProofs.jackLower_ne_zero _ _
  have hj :
      (∏ c ∈ (stair 3).cells, jackHook jackAlpha (petersenState F 2 c).flip (stair 3) c) *
        (∏ c ∈ (stair 3).cells, jackHook jackAlpha (petersenState F 2 c) (stair 3) c) =
        jackNorm jackAlpha (stair 3) := by
    rw [← Finset.prod_mul_distrib]
    simp only [jackHook_flip_mul, jackNorm]
  rw [div_eq_div_iff hb (UnionCorr.GrojProofs.jackNorm_ne_zero _),
    mul_assoc (a := _ * _) (b := ∏ c ∈ (stair 3).cells, _), hj]

/-- Equation `eq:bigequation` at the all-zero parameters of both window families. -/
theorem micklerWindow_zero :
    MicklerWindowAt ⟨0, 0, 0, 0, 0, 0⟩ (.rows 0) ∧
      MicklerWindowAt ⟨0, 0, 0, 0, 0, 0⟩ (.cols 0) := by
  suffices h : MicklerWindowAt zeroGaps (.rows 0) from ⟨h, h⟩
  intro P hP
  rw [windowFactor_zero, one_mul, zeroShape_mu, zeroShape_nu, zeroShape_lam,
    jackPair_eq_petersenJackValue hP]
  unfold windowPetersenValue petersenJackValue
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  rintro ⟨F, n⟩ _
  change (n : RatFunc ℚ) * _ = _
  rw [markedRatio_zero, div_eq_mul_inv, mul_assoc]

end MacStanleySums.C2
