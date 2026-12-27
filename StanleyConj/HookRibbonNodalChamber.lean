import StanleyConj.HookRibbonNodalOrientation

/-!
# Testing the residual character on consecutive endpoints

Agreement of the loop, the diagonal entries and the successive
inverse upper entries determines all matrix and pivot characters.
This lets us construct the chamber from endpoint inequalities
instead of postulating equality at every coordinate.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo UnionCorr Characters Circular

variable {σ : Type} {a b p : ℕ}

/-- The diagonal and first superdiagonal generate all entry weights.
The proof first fills the top row from left to right and then uses
the rectangle relation. -/
theorem tt_mem_of_diagonal (S : AddSubgroup (Wt (p+1)))
    (hd : ∀ i, tt i i ∈ S)
    (hg : ∀ (i : Fin (p+1)) (h : i.val+1 < p+1), tt i ⟨i.val+1, h⟩ ∈ S)
    (i j : Fin (p+1)) : tt i j ∈ S := by
  have ht (k : ℕ) (hk : k < p+1) : tt 0 (⟨k, hk⟩ : Fin (p+1)) ∈ S := by
    induction k with
    | zero => exact hd 0
    | succ k ih =>
      let m : Fin (p+1) := ⟨k, by omega⟩
      have he : tt 0 ⟨k+1, hk⟩ = tt (0 : Fin (p+1)) m - tt m m + tt m ⟨k+1, hk⟩ := by
        unfold tt
        abel
      rw [he]
      exact S.add_mem (S.sub_mem (ih m.isLt) (hd m)) (hg m hk)
  rw [show tt i j = tt i i - tt 0 i + tt 0 j by unfold tt; abel]
  exact S.add_mem (S.sub_mem (hd i) (ht i i.isLt)) (ht j j.isLt)

/-- In a chamber the diagonal node ratio gives the whole prescribed
diagonal monomial. -/
theorem chamber_diag (c : Chamber σ p) (i : Fin p) :
    nodeXU c.values i / nodeYU c.values i = character (c.diag i) := by
  rw [nodeXU_eq, mul_div_cancel_right₀ _ (c.admissible.distinct.Y_ne _),
    ← c.exponent_diag, character_add]
  simp [spanAt, i.isLt, Chamber.values]

/-- The ratio at consecutive endpoints gives the prescribed gap
monomial, without the unused last gap. -/
theorem chamber_gap (c : Chamber σ p) (i : Fin p) (hi : i.val + 1 < p) :
    nodeYU c.values i / nodeXU c.values ⟨i.val+1, hi⟩ = character (c.gap i) := by
  rw [nodeYU_div_nodeXU c.admissible.ne_zero (by exact Nat.lt_succ_self _),
    ← c.exponent_gap i hi, character_add]
  simp [downExp, gapAt, i.isLt, mono_add, mono_single, Chamber.values]

variable [Fintype σ]

/-- The loop character is the Laurent monomial of the difference
of the two nonnegative plane exponents. -/
theorem chamber_beta (c : Chamber σ p) :
    laurent (fun j => c.delta j) = c.values .q / c.values .t := by
  apply (eq_div_iff (c.admissible.ne_zero .t)).mpr
  change _ * character (c.exponent .t) = character (c.exponent .q)
  rw [← laurent_nat, ← laurent_nat, ← laurent_add]
  apply congrArg laurent
  ext j
  simp only [Pi.add_apply]
  have := c.exponent_sub j
  omega

/-- If a lattice map reproduces the loop, the diagonal entries
and the consecutive gaps of a chamber, the two characters agree
on all weights of the germ, including both pivots. -/
theorem chamber_wY (E : Wt (a+b+1) →+ (σ → ℤ)) (c : Chamber σ (a+b+1))
    (hβ : E bet = fun j => c.delta j)
    (hd : ∀ i, E (tt i i) = fun j => (c.diag i j : ℤ))
    (hg : ∀ (i : Fin (a+b+1)) (h : i.val + 1 < a+b+1),
      E (-tt i ⟨i.val + 1, h⟩) = fun j => (c.gap i j : ℤ)) (x : YCoord (a+b+1)) :
    laurent (E (wY a b x)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b x) := by
  have h := c.admissible.distinct
  let F : Wt (a+b+1) →+ Additive (Rat σ) :=
    { toFun := fun x => Additive.ofMul (laurent (E x))
      map_zero' := by change laurent (E 0) = 1; simp [laurent]
      map_add' := fun x y => congrArg Additive.ofMul
        ((congrArg laurent (map_add E x y)).trans (laurent_add _ _)) }
  let M : Wt (a+b+1) →+ Additive (Rat σ) :=
    { toFun := fun w => Additive.ofMul (matrixCharacter (c.values .q / c.values .t)
        (nodeXU c.values) (nodeYU c.values) w)
      map_zero' := by
        change matrixCharacter (c.values .q / c.values .t) (nodeXU c.values)
          (nodeYU c.values) 0 = 1
        exact Finsupp.prod_zero_index
      map_add' := fun u v => congrArg Additive.ofMul
        (matrixCharacter_add h.beta h.X_ne h.Y_ne u v) }
  let S := F.eqLocus M
  have hb : bet ∈ S := by
    change laurent (E bet) = matrixCharacter (c.values .q / c.values .t)
      (nodeXU c.values) (nodeYU c.values) bet
    rw [hβ, chamber_beta]
    simp [matrixCharacter, bet, Finsupp.prod_single_index]
  have he (i j : Fin (a+b+1)) : tt i j ∈ S ↔
      laurent (E (tt i j)) = nodeXU c.values j / nodeYU c.values i := by
    rw [← matrixCharacter_A (c.values .q / c.values .t)]
    rfl
  have ht (i j : Fin (a+b+1)) : tt i j ∈ S := by
    apply tt_mem_of_diagonal
    · intro k
      rw [he, hd, laurent_nat, chamber_diag]
    · intro k hk
      let l : Fin (a+b+1) := ⟨k.val+1, hk⟩
      have hx : laurent (E (-tt k l)) = nodeYU c.values k / nodeXU c.values l := by
        rw [hg k hk, laurent_nat, chamber_gap c k hk]
      rw [he, ← inv_div, ← hx]
      apply eq_inv_of_mul_eq_one_left
      rw [← laurent_add, ← map_add, add_neg_cancel, map_zero]
      simp [laurent]
  suffices wY a b x ∈ S from this
  cases x with
  | A i j => exact ht i j
  | B j i => exact S.sub_mem hb (ht i j)
  | U => exact S.sub_mem (S.sum_mem fun i _ => ht i i) (S.zsmul_mem hb _)
  | V => exact S.sub_mem (S.zsmul_mem hb _) (S.sum_mem fun i _ => ht i i)

/-- Construct a chamber from its inequalities on the lattice map.
Only consecutive gaps have to be checked. The last gap is set to
zero and has no effect on any node ratio. -/
theorem exists_chamber (E : Wt (a+b+1) →+ (σ → ℤ))
    (hpos : ∃ j, 0 < E bet j) (hneg : ∃ j, E bet j < 0)
    (hd : ∀ i j, 0 ≤ E (tt i i) j ∧ E bet j ≤ E (tt i i) j)
    (hg : ∀ (i : Fin (a+b+1)) (h : i.val+1 < a+b+1) j,
      0 ≤ E (-tt i ⟨i.val+1, h⟩) j ∧ -E bet j ≤ E (-tt i ⟨i.val+1, h⟩) j) :
    ∃ c : Chamber σ (a+b+1), ∀ x : YCoord (a+b+1), laurent (E (wY a b x)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b x) := by
  let G (i : Fin (a+b+1)) : σ → ℤ :=
    if h : i.val+1 < a+b+1 then E (-tt i ⟨i.val+1, h⟩) else 0
  let n (x : σ → ℤ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (x j).toNat
  have hn (x : σ → ℤ) (j : σ) : n x j = (x j).toNat := rfl
  have he (i : Fin (a+b+1)) (h : i.val+1 < a+b+1) : G i = E (-tt i ⟨i.val+1, h⟩) :=
    by simp only [G, h, ↓reduceDIte]
  let c : Chamber σ (a+b+1) :=
    { delta := Finsupp.equivFunOnFinite.symm (E bet)
      diag := fun i => n (E (tt i i))
      gap := fun i => n (G i)
      diag_bound := fun i j => (hd i j).2.trans ((Int.toNat_of_nonneg (hd i j).1).symm.le)
      gap_bound := by
        intro i hi j
        rw [he i hi]
        exact (hg i hi j).2.trans ((Int.toNat_of_nonneg (hg i hi j).1).symm.le)
      pos := hpos
      neg := hneg }
  refine ⟨c, chamber_wY E c rfl ?_ ?_⟩
  · intro i
    funext j
    exact (Int.toNat_of_nonneg (hd i j).1).symm
  · intro i hi
    funext j
    change _ = (n (G i) j : ℤ)
    rw [he i hi, hn, Int.toNat_of_nonneg (hg i hi j).1]

variable {ν lam : YoungDiagram} {r l : ℕ}

open UnionCorr.Window Geo.PLem

/-- The three exponents of the loop for the independent variables
`q z, t z, z`. -/
theorem dilation_beta (R : BlockData r l a b ν lam) :
    dilation 1 (circularTorus R bet) = ![1, -1, 2] := by
  ext k
  fin_cases k <;> simp [dilation, circularTorus, BlockData.torus, entryDegree,
    matrixHom, bet, Finsupp.linearCombination_single, wt2, chiOf]

/-- The exponent vector of an entry has plane components read from
the two endpoint cells and last component one plus their sum. -/
theorem dilation_tt (R : BlockData r l a b ν lam) (i j : Fin (a+b+1)) :
    dilation 1 (circularTorus R (tt i j)) =
      let x := 1 + ((R.source j).val.val.2 : ℤ) - (R.target i).val.val.2
      let y := ((R.target i).val.val.1 : ℤ) - (R.source j).val.val.1
      ![x, y, 1 + (x + y)] := by
  have he : R.torus (tt i j) =
      dirWt .x + cellWt (R.source j).val.val - cellWt (R.target i).val.val :=
    (matrixHom_weights (a := a) (b := b) (fun k => cellWt (R.source k).val.val)
      (fun k => cellWt (R.target k).val.val) i j).1
  ext k
  fin_cases k <;> simp [dilation, circularTorus, entryDegree, chiOf_tt, he, cellWt, dirWt]
  ring

/-- The endpoint inequalities in the conclusions of `ends_same` and
`ends_next` in `HookRibbonEnds` imply all chamber bounds. We take the
inequalities as hypotheses and calculate the additional scalar component
here. The restriction may retain the last axis or use the two plane axes
alone. -/
theorem endpoint_chamber (R : BlockData r l a b ν lam)
    (hd : ∀ i, (R.target i).val.val.2 ≤ (R.source i).val.val.2 ∧
      (R.source i).val.val.1 ≤ (R.target i).val.val.1)
    (hg : ∀ i j, i < j → (R.source j).val.val.2 + 1 ≤ (R.target i).val.val.2 ∧
      (R.target i).val.val.1 + 1 ≤ (R.source j).val.val.1)
    (s : σ → Fin 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1) :
    ∃ c : Chamber σ (a+b+1), ∀ x : YCoord (a+b+1),
      laurent (fun j => dilation 1 (circularTorus R (wY a b x)) (s j)) =
        matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b x) := by
  let E : Wt (a+b+1) →+ (σ → ℤ) :=
    { toFun := fun w j => dilation 1 (circularTorus R w) (s j)
      map_zero' := by ext j; simp
      map_add' := by intro w v; ext j; simp }
  refine exists_chamber E ?_ ?_ ?_ ?_
  · obtain ⟨j, hj⟩ := h0
    exact ⟨j, by simp [E, dilation_beta, hj]⟩
  · obtain ⟨j, hj⟩ := h1
    exact ⟨j, by simp [E, dilation_beta, hj]⟩
  · intro i k
    have := hd i
    simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dilation_tt, dilation_beta]
    generalize s k = j
    fin_cases j <;> simp <;> omega
  · intro i h k
    have := hg i ⟨i.val+1, h⟩ (Nat.lt_succ_self _)
    simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_neg, Pi.neg_apply, dilation_tt, dilation_beta]
    generalize s k = j
    fin_cases j <;> simp <;> omega

/-- Balanced-rank positivity for independent `q z, t z, z` on the actual
cone. The inequalities are those of the ordered endpoints in
`HookRibbonEnds`. No orientation, chamber, product presentation or
regularity hypotheses remain beyond the window comparison, the endpoint
bounds and the two circular inputs. -/
theorem torusCoefficient_positive_balanced
    {A : TangentCoordinates ν (hookShape r l) lam} {L : Type} (D : ConeGrading A L)
    (hW : WGA.WindowGermTCwAt ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a+b+1) ≃ SourceEnd ν lam)
    (tgt : Fin (a+b+1) ≃ TargetEnd ν lam)
    (hd : ∀ i, (tgt i).val.val.2 ≤ (src i).val.val.2 ∧ (src i).val.val.1 ≤ (tgt i).val.val.1)
    (hg : ∀ i j, i < j → (src j).val.val.2 + 1 ≤ (tgt i).val.val.2 ∧
      (tgt i).val.val.1 + 1 ≤ (src j).val.val.1)
    (hab : a = b) (ι : Fin 2 ↪ Fin 3)
    (hi : PivotSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b)) :
    PositiveNormalization lam.size
      (torusCoefficient D (Characters.planeMap ι) ((dilation 1).comp D.physical)) := by
  let R := rankBlockData hh hv hsq src tgt
  obtain ⟨c, hc⟩ := endpoint_chamber R hd hg (id : Fin 3 → Fin 3) ⟨0, rfl⟩ ⟨1, rfl⟩
  refine torusCoefficient_positive D hW hle hs hh hv hsq src tgt (dilation 1) ι c ?_
    (oriented_dilation r l hle hsq) hi hp
  intro i
  have he : circularTorus R (wY a b i) = addDeg (R.residual i) :=
    congrFun (circularTorus_wY R hab) i
  exact (congrArg (fun w => laurent (dilation 1 w)) he.symm).trans (hc i)

/-- The Macdonald plane axes after forgetting cone dilation. -/
def macAxes : (TBasis →₀ ℤ) →+ (Fin 2 → ℤ) where
  toFun w := ![w .e1, -w .e2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp
    ring

/-- The first two axes agree with the geometric plane weights
for every rank, including both pivots. -/
theorem macAxes_residual (R : BlockData r l a b ν lam) (i : YCoord (a+b+1)) :
    macAxes (addDeg (R.residual i)) =
      fun j : Fin 2 => dilation 1 (circularTorus R (wY a b i)) j.castSucc := by
  ext j
  fin_cases j <;> simp [macAxes, addDeg, BlockData.residual, dilation, circularTorus,
    Fin.castSucc]

/-- After forgetting scalar degree, the plane signs orient every
normal factor without any monomial substitution. -/
theorem oriented_macAxes (r l : ℕ) (hle : ν ≤ lam) (hsq : NoSquare ν lam) :
    ∀ γ ∈ (hookNormalWts r l ν lam).map addDeg, Oriented (macAxes γ) := by
  intro γ hγ
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hγ
  rcases normalSign_hook hle hsq hw with h | h
  · left
    intro i
    fin_cases i <;> simp [macAxes, addDeg] <;> omega
  · right
    intro i
    fin_cases i <;> simp [macAxes, addDeg] <;> omega

/-- For all residual ranks the same endpoint inequalities yield
positivity of the plane restriction. This specialization drops
scalar degree and thus imposes no equality of the two ranks. -/
theorem torusCoefficient_positive_plane
    {A : TangentCoordinates ν (hookShape r l) lam} {L : Type} (D : ConeGrading A L)
    (hW : WGA.WindowGermTCwAt ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a+b+1) ≃ SourceEnd ν lam)
    (tgt : Fin (a+b+1) ≃ TargetEnd ν lam)
    (hd : ∀ i, (tgt i).val.val.2 ≤ (src i).val.val.2 ∧ (src i).val.val.1 ≤ (tgt i).val.val.1)
    (hg : ∀ i j, i < j → (src j).val.val.2 + 1 ≤ (tgt i).val.val.2 ∧
      (tgt i).val.val.1 + 1 ≤ (src j).val.val.1)
    (hi : PivotSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b)) :
    PositiveNormalization lam.size (torusCoefficient D
      (Characters.planeMap (Function.Embedding.refl _)) (macAxes.comp D.physical)) := by
  let R := rankBlockData hh hv hsq src tgt
  obtain ⟨c, hc⟩ := endpoint_chamber R hd hg (Fin.castSucc : Fin 2 → Fin 3) ⟨0, rfl⟩ ⟨1, rfl⟩
  refine torusCoefficient_positive D hW hle hs hh hv hsq src tgt macAxes _ c ?_
    (oriented_macAxes r l hle hsq) hi hp
  intro i
  exact (congrArg laurent (macAxes_residual R i)).trans (hc i)

end SymFun.HookRibbon.Nodal
