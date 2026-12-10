import StanleyConj.KTTHookModelCells
import StanleyConj.KTTHookModelConj

/-!
# `KTT.HookModel`: the maps `Θ` and `Ξ`

Defines the polynomial maps `Θ` from `𝔸_A` to `𝔸_Y` and `Ξ` from `𝔸_Y` to `𝔸_A`, and proves that
`Θ ∘ Ξ` is the identity.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Sections 4 and 5: the map `u` before Lemma 4.4, Step 15 (the maps
`Θ`, `Ξ`), Step 16 (`Θ ∘ Ξ = id`), Lemma 4.3 (`lem:atA`) and Step 17 (`Ξ ∘ Θ = id` on `𝒜°_T`),
Step 20 (base points).

The coordinates of `𝔸_A` are `Window.ACoord μ (hook21 k) λ` (the entries of `X - X_T`, `Y - Y_T`
and the chart coordinates), those of `𝔸_Y` are `YCoord (k + 2) ⊕ Fin (k + 1)`; of the last `k + 1`
coordinates the one of index `0` is `e` and the one of index `j + 1` is `p_j`. The boxes of `λ/μ`
are numbered by `ι`.

* `psiB B e = χ^{(1)}(y - e)`, `uOf A B a_p b_p e p`: the tuple `u(a_p, A, B, b_p; e, p)` of the note.
* `thetaPt X Y u`: the point `((-1)^s a, X - p(Y), Y - e, (-1)^{s-1} b; e, p)`, the value of `Θ`
  at `(X, Y, z)` for `u = κ(z)`; `xiPt A B u`: the point `(A + p(B + e), B + e, ζ(u))`, the value
  of `Ξ` at `y` for `u = u(y)`, in the coordinates centred at `a_T`.
* `ThS`, `XiS`: the pull-backs `f ↦ f ∘ Θ` and `G ↦ G ∘ Ξ` as algebra maps (Step 15).
* `XiS_ThS` (Step 16): `Θ ∘ Ξ = id` as polynomial maps.
* `conj_of_mem_Aset` (Lemma 4.3) and `xiAt_thetaAt` (Step 17) are in `KTTHookModelSteps.lean`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {k : ℕ}

/-- The coordinates of `𝔸_Y = V'_s ⊕ ℂ ⊕ ℂ^{s-1}` for `s = k + 2`. -/
abbrev YC (k : ℕ) := YCoord (k + 2) ⊕ Fin (k + 2 - 1)

/-- The coordinates of `𝔸_A` centred at `a_T`. -/
abbrev AC (μ lam : YoungDiagram) (k : ℕ) := Window.ACoord μ (hook21 k) lam

/-- The index of `e` among the last `k + 1` coordinates. -/
def eIdx (k : ℕ) : Fin (k + 2 - 1) := ⟨0, by omega⟩

/-- The index of `p_j`. -/
def pIdx (j : Fin k) : Fin (k + 2 - 1) := ⟨j + 1, by have := j.isLt; omega⟩

/-- Evaluating at `z` the substitution of the polynomials `g_v` into `f` equals evaluating `f` at
the point with coordinates `g_v(z)`. -/
theorem eval_aeval_eq {σ τ : Type*} (z : σ → ℂ) (g : τ → MvPolynomial σ ℂ)
    (f : MvPolynomial τ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval g f) = MvPolynomial.eval (fun v => MvPolynomial.eval z (g v)) f := by
  have h : (MvPolynomial.eval z).comp (MvPolynomial.aeval g : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom =
      MvPolynomial.eval (fun v => MvPolynomial.eval z (g v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro v
      simp
  exact RingHom.congr_fun h f

/-! ## The tuple of a point of `𝔸_Y` -/

section Tuple

variable {S : Type*} [CommRing S]

theorem divX_map' {S' : Type*} [CommRing S'] (f : S →+* S') (p : S[X]) :
    p.divX.map f = (p.map f).divX := by
  ext n
  simp [coeff_divX, coeff_map]

/-- `ψ_B(y) = χ^{(1)}(y - e)`, `χ` the characteristic polynomial of `B`. -/
def psiB {s : ℕ} (B : Matrix (Fin s) (Fin s) S) (e : S) : S[X] := B.charpoly.divX.comp (X - C e)

theorem psiB_map {S' : Type*} [CommRing S'] (f : S →+* S') {s : ℕ} (B : Matrix (Fin s) (Fin s) S)
    (e : S) : (psiB B e).map f = psiB (B.map f) (f e) := by
  rw [psiB, psiB, Polynomial.map_comp, divX_map', Matrix.charpoly_map]
  simp

/-- **The map `u`** (before Lemma 4.4 of the note):
`u(a_p, A, B, b_p; e, p) = (e, p, (-1)^s a_p, (-1)^{s-1} b_p, tr A, ψ_B)` for `s = k + 2`. -/
def uOf (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (ap bp e : S) (p : Fin k → S) : PVar k → S
  | .e => e
  | .p j => p j
  | .a => (-1) ^ (k + 2) * ap
  | .b => (-1) ^ (k + 1) * bp
  | .t => A.trace
  | .ψ i => (psiB B e).coeff i

theorem uOf_map {S' : Type*} [CommRing S'] (f : S →+* S') (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (ap bp e : S) (p : Fin k → S) :
    f ∘ uOf A B ap bp e p = uOf (A.map f) (B.map f) (f ap) (f bp) (f e) (f ∘ p) := by
  funext v
  rcases v with _ | j | _ | _ | _ | i
  · rfl
  · rfl
  · simp [uOf]
  · simp [uOf]
  · show f A.trace = (A.map f).trace
    rw [AddMonoidHom.map_trace]
  · show f ((psiB B e).coeff i) = (psiB (B.map f) (f e)).coeff i
    rw [← psiB_map, coeff_map]

end Tuple

/-! ## Ring homomorphisms and the model matrices -/

section Maps

variable {S S' : Type*} [CommRing S] [CommRing S']

theorem Ymod_map (f : S →+* S') (u : PVar k → S) : (Ymod u).map f = Ymod (f ∘ u) := by
  rw [Ymod, Matrix.map_mul, Matrix.map_mul, Uinv_map, Ym_map, Um_map]
  rfl

theorem Xmod_map (f : S →+* S') (u : PVar k → S) : (Xmod u).map f = Xmod (f ∘ u) := by
  rw [Xmod, Matrix.map_mul, Matrix.map_mul, Matrix.map_add _ (map_add f), Uinv_map, Qm_map,
    aeval_map_matrix, Ym_map, pP_map, Um_map]
  rfl

end Maps

/-! ## The points `Θ(x)` and `Ξ(y)` -/

section Points

variable {S : Type*} [CommRing S]

/-- **The value of `Θ`** (Step 15) at a point with matrices `X`, `Y` and tuple `u = κ(z)`:
`((-1)^s a, X - p(Y), Y - e, (-1)^{s-1} b; e, p)`. -/
def thetaPt (Xm Ym' : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (u : PVar k → S) : YC k → S
  | .inl .ap => (-1) ^ (k + 2) * u .a
  | .inl (.c (.A i j)) => (Xm - aeval Ym' (pP u)) i j
  | .inl (.c (.B j i)) => (Ym' - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) j i
  | .inl (.c .Bp) => (-1) ^ (k + 1) * u .b
  | .inr j => if h : (j : ℕ) = 0 then u .e else u (.p ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩)

/-- For a ring homomorphism `f`, applying `f` to the coordinates of `thetaPt X Y u` gives
`thetaPt (f(X)) (f(Y)) (f ∘ u)`. -/
theorem thetaPt_map {S' : Type*} [CommRing S'] (f : S →+* S')
    (Xm Ym' : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (u : PVar k → S) :
    f ∘ thetaPt Xm Ym' u = thetaPt (Xm.map f) (Ym'.map f) (f ∘ u) := by
  funext v
  rcases v with (_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) | j
  · simp [thetaPt]
  · show f ((Xm - aeval Ym' (pP u)) i j) = (Xm.map f - aeval (Ym'.map f) (pP (f ∘ u))) i j
    rw [← pP_map, ← aeval_map_matrix, ← Matrix.map_sub _ (map_sub f)]
    rfl
  · show f ((Ym' - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) j i) =
      (Ym'.map f - f (u .e) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S')) j i
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      smul_eq_mul, map_sub, map_mul]
    split_ifs <;> simp
  · simp [thetaPt]
  · simp only [Function.comp_apply, thetaPt]
    split_ifs <;> rfl

variable {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/-- **The value of `Ξ`** (Step 15) at a point with matrices `A`, `B` and tuple `u = u(y)`:
`(A + p(B + e), B + e, ζ(u))`, in the coordinates centred at `a_T`. -/
def xiPt [Algebra ℂ S] (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (u : PVar k → S) :
    AC μ lam k → S
  | .inl (.x, k', l') => (A + aeval (B + u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S))
      (pP u)) (ι k') (ι l') - algebraMap ℂ S (Window.skewMat μ lam .x k' l')
  | .inl (.y, k', l') => (B + u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) (ι k') (ι l') -
      algebraMap ℂ S (Window.skewMat μ lam .y k' l')
  | .inr v => chartPt (Xmod u) (Ymod u) v

theorem xiPt_map [Algebra ℂ S] {S' : Type*} [CommRing S'] [Algebra ℂ S'] (f : S →ₐ[ℂ] S')
    (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (u : PVar k → S) :
    f ∘ xiPt ι A B u = xiPt ι (A.map f) (B.map f) (f ∘ u) := by
  have hB : (B + u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S)).map f =
      B.map f + f (u .e) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S') := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_add, map_mul]
    split_ifs <;> simp
  funext v
  rcases v with ⟨d, k', l'⟩ | v
  · cases d
    · show f (_ - _) = _
      rw [map_sub, AlgHom.commutes]
      congr 1
      show f ((A + aeval (B + u .e • 1) (pP u)) (ι k') (ι l')) = _
      have e1 := aeval_map_matrix (f : S →+* S') (B + u .e • 1) (pP u)
      rw [pP_map] at e1
      simp only [AlgHom.coe_toRingHom] at e1
      rw [← Matrix.map_apply (f := ⇑f), Matrix.map_add _ (map_add f), e1, hB]
      rfl
    · show f (_ - _) = _
      rw [map_sub, AlgHom.commutes]
      congr 1
      rw [← Matrix.map_apply (f := ⇑f), hB]
      rfl
  · show f (chartPt (Xmod u) (Ymod u) v) = chartPt (Xmod (f ∘ u)) (Ymod (f ∘ u)) v
    have h := congrFun (chartPt_map (f : S →+* S') (Xmod u) (Ymod u)) v
    rw [Xmod_map, Ymod_map] at h
    exact h

end Points

/-! ## The two algebra maps (Step 15) -/

section Generic

variable {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/-- The matrix `A` of coordinates of `𝔸_Y`. -/
def AgY (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ) :=
  fun i j => MvPolynomial.X (.inl (.c (.A i j)))

/-- The matrix `B` of coordinates of `𝔸_Y`. -/
def BgY (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ) :=
  fun j i => MvPolynomial.X (.inl (.c (.B j i)))

/-- The tuple `u(y)` for the coordinates `y` of `𝔸_Y`. -/
def uY (k : ℕ) : PVar k → MvPolynomial (YC k) ℂ :=
  uOf (AgY k) (BgY k) (MvPolynomial.X (.inl .ap)) (MvPolynomial.X (.inl (.c .Bp)))
    (MvPolynomial.X (.inr (eIdx k))) (fun j => MvPolynomial.X (.inr (pIdx j)))

/-- **`G ↦ G ∘ Ξ`**. -/
def XiS : MvPolynomial (AC μ lam k) ℂ →ₐ[ℂ] MvPolynomial (YC k) ℂ :=
  MvPolynomial.aeval (xiPt ι (AgY k) (BgY k) (uY k))

/-- The matrix `X_T + (x_{kl})` (for `d = x`) or `Y_T + (y_{kl})` of coordinates of `𝔸_A`, with the
boxes numbered by `ι`. -/
def MA (d : Dir) : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (AC μ lam k) ℂ) :=
  fun i j => MvPolynomial.C (Window.skewMat μ lam d (ι.symm i) (ι.symm j)) +
    MvPolynomial.X (.inl (d, ι.symm i, ι.symm j))

/-- The chart matrices of the coordinates of `𝔸_A`. -/
def ZA (d : Dir) : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (AC μ lam k) ℂ) :=
  chartMat (fun v => MvPolynomial.X (.inr v)) d

/-- **`f ↦ f ∘ Θ`**. -/
def ThS : MvPolynomial (YC k) ℂ →ₐ[ℂ] MvPolynomial (AC μ lam k) ℂ :=
  MvPolynomial.aeval (thetaPt (MA ι .x) (MA ι .y) (kap (ZA (μ := μ) (lam := lam) .x) (ZA .y)))

/-- The matrix `matAt z d` with the boxes numbered by `ι`. -/
def matF (z : AC μ lam k → ℂ) (d : Dir) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  (Window.matAt z d).submatrix ι.symm ι.symm

theorem MA_map (z : AC μ lam k → ℂ) (d : Dir) :
    (MA ι d).map (MvPolynomial.eval z) = matF ι z d := by
  ext i j
  simp [MA, matF, Window.matAt]

theorem ZA_map (z : AC μ lam k → ℂ) (d : Dir) :
    (ZA (μ := μ) (lam := lam) d).map (MvPolynomial.eval z) = chartMat (z ∘ Sum.inr) d := by
  rw [ZA, chartMat_map]
  show chartMat (fun v => MvPolynomial.eval z (MvPolynomial.X (Sum.inr v))) d = _
  simp only [MvPolynomial.eval_X]
  rfl

/-- The point `Θ(z)`. -/
def thetaAt (z : AC μ lam k → ℂ) : YC k → ℂ :=
  thetaPt (matF ι z .x) (matF ι z .y) (kap (chartMat (z ∘ Sum.inr) .x) (chartMat (z ∘ Sum.inr) .y))

/-- The value at `z` of the pull-back `f ∘ Θ` (`ThS`) is the value of `f` at `Θ(z)`. -/
theorem eval_ThS (z : AC μ lam k → ℂ) (f : MvPolynomial (YC k) ℂ) :
    MvPolynomial.eval z (ThS ι f) = MvPolynomial.eval (thetaAt ι z) f := by
  have h := thetaPt_map (MvPolynomial.eval z) (MA ι .x) (MA ι .y)
    (kap (ZA (μ := μ) (lam := lam) .x) (ZA .y))
  rw [MA_map, MA_map, kap_map, ZA_map, ZA_map] at h
  have h' : (fun v => MvPolynomial.eval z (thetaPt (MA ι .x) (MA ι .y)
      (kap (ZA (μ := μ) (lam := lam) .x) (ZA .y)) v)) = thetaAt ι z := h
  rw [ThS, eval_aeval_eq, h']

/-- The matrix `A` at a point of `𝔸_Y`. -/
def matAy (y : YC k → ℂ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := fun i j => y (.inl (.c (.A i j)))

/-- The matrix `B` at a point of `𝔸_Y`. -/
def matBy (y : YC k → ℂ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := fun j i => y (.inl (.c (.B j i)))

/-- The tuple `u(y)` at a point. -/
def uAt (y : YC k → ℂ) : PVar k → ℂ :=
  uOf (matAy y) (matBy y) (y (.inl .ap)) (y (.inl (.c .Bp))) (y (.inr (eIdx k)))
    (fun j => y (.inr (pIdx j)))

/-- The point `Ξ(y)`. -/
def xiAt (y : YC k → ℂ) : AC μ lam k → ℂ := xiPt ι (matAy y) (matBy y) (uAt y)

/-- The value at `y` of the pull-back `G ∘ Ξ` (`XiS`) is the value of `G` at `Ξ(y)`. -/
theorem eval_XiS (y : YC k → ℂ) (G : MvPolynomial (AC μ lam k) ℂ) :
    MvPolynomial.eval y (XiS ι G) = MvPolynomial.eval (xiAt ι y) G := by
  have h := xiPt_map ι (MvPolynomial.aeval y : MvPolynomial (YC k) ℂ →ₐ[ℂ] ℂ) (AgY k) (BgY k) (uY k)
  have hA : (AgY k).map (MvPolynomial.aeval y : MvPolynomial (YC k) ℂ →ₐ[ℂ] ℂ) = matAy y := by
    ext i j
    simp [AgY, matAy]
  have hB : (BgY k).map (MvPolynomial.aeval y : MvPolynomial (YC k) ℂ →ₐ[ℂ] ℂ) = matBy y := by
    ext i j
    simp [BgY, matBy]
  have hu : (MvPolynomial.aeval y : MvPolynomial (YC k) ℂ →ₐ[ℂ] ℂ) ∘ uY k = uAt y := by
    rw [uY, ← AlgHom.coe_toRingHom, uOf_map]
    simp only [AlgHom.coe_toRingHom]
    rw [hA, hB, uAt]
    have hp : (⇑(MvPolynomial.aeval y) ∘ fun j : Fin k =>
        (MvPolynomial.X (Sum.inr (pIdx j)) : MvPolynomial (YC k) ℂ)) = fun j => y (.inr (pIdx j)) := by
      funext j
      simp
    rw [hp]
    simp only [MvPolynomial.aeval_X]
  rw [hA, hB, hu] at h
  have h' : (fun v => MvPolynomial.eval y (xiPt ι (AgY k) (BgY k) (uY k) v)) = xiAt ι y := by
    funext v
    have := congrFun h v
    simpa [xiAt] using this
  rw [XiS, eval_aeval_eq, h']

end Generic

end

end Hook

end KTT

end UnionCorr
