import StanleyConj.S6Defs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The minors `wedge3` at the 3-subsets `plSet m`

This file holds the elementary tools for `S6Plucker.lean` on the coordinates of `Λ³ℂ⁶` indexed by
3-subsets. No source is used.

* `plT m`: the three elements of `plSet m` in increasing order, and `wedge3_plSet`: the coordinate
  of `wedge3 v` at `plSet m` is the determinant of the rows `plT m 0 < plT m 1 < plT m 2`.
* `wedge3_perm`: a permutation `σ` of the six rows sends the coordinate at `J` to a sign times the
  coordinate at `σ(J)`; the sign depends on `σ` and `J` only.
* `plE`: the bijection `plSet` from the 20 coordinates to the 3-subsets of `Fin 6`.
* `eps`: the signs of `YPlucker`. `Dset`: the decomposable vectors in the coordinates `eps m * z m`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## The elements of `plSet m` in increasing order -/

/-- The elements of `plSet m` in increasing order. -/
def plT : YCoord 3 → Fin 3 → Fin 6
  | .ap => ![0, 1, 2]
  | .c (.A i j) => ![if i = 0 then 1 else 0, if i = 2 then 1 else 2, ![3, 4, 5] j]
  | .c (.B j i) => ![![0, 1, 2] i, if j = 0 then 4 else 3, if j = 2 then 4 else 5]
  | .c .Bp => ![3, 4, 5]

/-- For each coordinate `m`, `plSet m = {plT m 0, plT m 1, plT m 2}` with
`plT m 0 < plT m 1 < plT m 2`. -/
theorem plSet_eq : ∀ m : YCoord 3,
    plSet m = {plT m 0, plT m 1, plT m 2} ∧ plT m 0 < plT m 1 ∧ plT m 1 < plT m 2 := by
  decide

/-- Each label `plSet m` has three elements. -/
theorem plSet_card : ∀ m : YCoord 3, (plSet m).card = 3 := by
  decide

/-- Different coordinates have different 3-subsets `plSet`. -/
theorem plSet_injective : Function.Injective plSet := by
  decide

/-- `plT m` is the increasing enumeration of `plSet m` (Mathlib's `orderEmbOfFin`). -/
theorem plT_eq (m : YCoord 3) : plT m = ⇑((plSet m).orderEmbOfFin (plSet_card m)) := by
  obtain ⟨hs, h01, h12⟩ := plSet_eq m
  refine Finset.orderEmbOfFin_unique (plSet_card m) (fun x => ?_) ?_
  · rw [hs]
    fin_cases x <;> simp
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact h01
    · exact h12

/-- The coordinate of `wedge3 v` at `plSet m` is the minor of the rows `plT m`. -/
theorem wedge3_plSet (v : Fin 3 → Fin 6 → ℂ) (m : YCoord 3) :
    wedge3 v (plSet m) = Matrix.det (fun (a b : Fin 3) => v b (plT m a)) := by
  rw [wedge3, dif_pos (plSet_card m), plT_eq m]

/-! ## Permutations of the rows -/

/-- A permutation `σ` of the six rows sends the coordinate at `J` to a sign times the coordinate
at `σ(J)`. -/
theorem wedge3_perm (σ : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ v : Fin 3 → Fin 6 → ℂ,
      wedge3 (fun b k => v b (σ k)) J = s * wedge3 v (J.map σ.toEmbedding) := by
  by_cases h : J.card = 3
  · have h' : (J.map σ.toEmbedding).card = 3 := by rw [Finset.card_map, h]
    have hmem : ∀ a : Fin 3, σ (J.orderEmbOfFin h a) ∈ J.map σ.toEmbedding := fun a =>
      Finset.mem_map_of_mem σ.toEmbedding (Finset.orderEmbOfFin_mem J h a)
    let τ : Fin 3 → Fin 3 := fun a =>
      ((J.map σ.toEmbedding).orderIsoOfFin h').symm ⟨σ (J.orderEmbOfFin h a), hmem a⟩
    have hτ : ∀ a, (J.map σ.toEmbedding).orderEmbOfFin h' (τ a) = σ (J.orderEmbOfFin h a) := by
      intro a
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp only [τ, OrderIso.apply_symm_apply]
    have hinj : Function.Injective τ := by
      intro a b hab
      have h1 := hτ a
      rw [hab, hτ b] at h1
      exact ((J.orderEmbOfFin h).injective (σ.injective h1)).symm
    let τe : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
    refine ⟨(((Equiv.Perm.sign τe : ℤˣ) : ℤ) : ℂ), ?_, fun v => ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign τe) with h1 | h1 <;> simp [h1]
    · rw [wedge3, dif_pos h, wedge3, dif_pos h']
      refine Eq.trans ?_ (Matrix.det_permute τe _)
      congr 1
      ext a b
      show v b (σ (J.orderEmbOfFin h a)) = v b ((J.map σ.toEmbedding).orderEmbOfFin h' (τ a))
      rw [hτ]
  · refine ⟨1, Or.inl rfl, fun v => ?_⟩
    have h' : ¬ (J.map σ.toEmbedding).card = 3 := by rwa [Finset.card_map]
    rw [wedge3, dif_neg h, wedge3, dif_neg h', mul_zero]

/-- The sign of `wedge3_perm`. -/
def permSign (σ : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) : ℂ :=
  Classical.choose (wedge3_perm σ J)

/-- The sign `permSign σ J` has square `1`. -/
theorem permSign_sq (σ : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) :
    permSign σ J * permSign σ J = 1 := by
  rcases (Classical.choose_spec (wedge3_perm σ J)).1 with h | h <;>
    · rw [permSign, h]
      norm_num

/-- The coordinate at `J` of `(v₀ ∘ σ) ∧ (v₁ ∘ σ) ∧ (v₂ ∘ σ)` is `permSign σ J` times the coordinate
of `v₀ ∧ v₁ ∧ v₂` at `σ(J)`. -/
theorem wedge3_comp_perm (σ : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (v : Fin 3 → Fin 6 → ℂ) :
    wedge3 (fun b k => v b (σ k)) J = permSign σ J * wedge3 v (J.map σ.toEmbedding) :=
  (Classical.choose_spec (wedge3_perm σ J)).2 v

/-! ## The coordinates and the 3-subsets -/

/-- The bijection `plSet` from the coordinates of `V'_3 ⊕ ℂ` to the 3-subsets of `Fin 6`. -/
def plE : YCoord 3 ≃ {J : Finset (Fin 6) // J.card = 3} :=
  Equiv.ofBijective (fun m => ⟨plSet m, plSet_card m⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => plSet_injective (congrArg Subtype.val h), by
        rw [Fintype.card_finset_len]
        decide⟩)

theorem plE_apply (m : YCoord 3) : (plE m : Finset (Fin 6)) = plSet m := rfl

theorem plSet_plE_symm (J : {J : Finset (Fin 6) // J.card = 3}) : plSet (plE.symm J) = J := by
  rw [← plE_apply, Equiv.apply_symm_apply]

/-- The permutation of the coordinates induced by a permutation of `Fin 6`. -/
def permE (σ : Equiv.Perm (Fin 6)) : YCoord 3 ≃ YCoord 3 where
  toFun m := plE.symm ⟨(plSet m).map σ.toEmbedding, by rw [Finset.card_map, plSet_card]⟩
  invFun m := plE.symm ⟨(plSet m).map σ.symm.toEmbedding, by rw [Finset.card_map, plSet_card]⟩
  left_inv m := by
    apply plSet_injective
    simp only [plSet_plE_symm, Finset.map_map]
    ext k
    simp
  right_inv m := by
    apply plSet_injective
    simp only [plSet_plE_symm, Finset.map_map]
    ext k
    simp

/-- The 3-subset of `permE σ m` is the image `σ(plSet m)`. -/
theorem plSet_permE (σ : Equiv.Perm (Fin 6)) (m : YCoord 3) :
    plSet (permE σ m) = (plSet m).map σ.toEmbedding :=
  plSet_plE_symm _

/-- The permutation of the coordinates induced by the complement of 3-subsets: `a_p ↔ b_p`,
`A_ij ↔ B_ji`. -/
def complE : YCoord 3 ≃ YCoord 3 where
  toFun
    | .ap => .c .Bp
    | .c (.A i j) => .c (.B j i)
    | .c (.B j i) => .c (.A i j)
    | .c .Bp => .ap
  invFun
    | .ap => .c .Bp
    | .c (.A i j) => .c (.B j i)
    | .c (.B j i) => .c (.A i j)
    | .c .Bp => .ap
  left_inv m := by rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> rfl
  right_inv m := by rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> rfl

/-- The 3-subset of `complE m` is the complement of `plSet m` in `Fin 6`. -/
theorem plSet_complE : ∀ m : YCoord 3, plSet (complE m) = (plSet m)ᶜ := by
  decide

/-! ## The signs and the decomposable vectors -/

/-- The signs of the Plücker coordinates: `-1` on `a_p`, `(-1)^i` on `A_ij`, `(-1)^j` on `B_ji`,
`1` on `b_p`. -/
def eps : YCoord 3 → ℂ
  | .ap => -1
  | .c (.A i _) => (-1) ^ (i : ℕ)
  | .c (.B j _) => (-1) ^ (j : ℕ)
  | .c .Bp => 1

/-- Each sign `eps m` has square `1`. -/
theorem eps_sq (m : YCoord 3) : eps m * eps m = 1 := by
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> simp [eps, ← mul_pow]

/-- Each sign `eps m` is `1` or `-1`. -/
theorem eps_or (m : YCoord 3) : eps m = 1 ∨ eps m = -1 := by
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · exact Or.inr rfl
  · rcases Nat.even_or_odd (i : ℕ) with h | h <;> simp [eps, h.neg_one_pow]
  · rcases Nat.even_or_odd (j : ℕ) with h | h <;> simp [eps, h.neg_one_pow]
  · exact Or.inl rfl

/-- The point with coordinates `eps m * wedge3 v (plSet m)`. -/
def wPt (v : Fin 3 → Fin 6 → ℂ) : YCoord 3 → ℂ := fun m => eps m * wedge3 v (plSet m)

/-- The decomposable vectors, in the coordinates `eps m * z m`. -/
def Dset : Set (YCoord 3 → ℂ) :=
  {z | ∃ v : Fin 3 → Fin 6 → ℂ, ∀ m, eps m * z m = wedge3 v (plSet m)}

/-- `z` is a decomposable vector (in the coordinates `eps m * z m`) if and only if `z = wPt v` for
some three vectors `v` of `ℂ⁶`. -/
theorem mem_Dset_iff (z : YCoord 3 → ℂ) : z ∈ Dset ↔ ∃ v, z = wPt v := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, funext fun m => ?_⟩
    rw [wPt, ← hv m, ← mul_assoc, eps_sq, one_mul]
  · rintro ⟨v, rfl⟩
    refine ⟨v, fun m => ?_⟩
    rw [wPt, ← mul_assoc, eps_sq, one_mul]

end

end S6

end UnionCorr
