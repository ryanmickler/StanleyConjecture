import StanleyConj.WGADenseChart
import StanleyConj.WGADensePoints

/-!
# Proposition 5.2 of the window germ note, step 3: `Π°_dis` contains a nonempty open subset of `Π°`

Proves that `Π°_dis` contains a nonempty open subset of `Π°` (`piDisOpen`). The statement is
`PiDisOpen` (`WGADenseDefs.lean`).

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), proof of Proposition 5.2 (`prop:dense`), third paragraph (lines 736–746).

## The polynomial `h`

`hPoly` is `det χ(X)`, where `χ` is the characteristic polynomial of `X_μ(z_1)` and `X` the matrix
on `ℂ^S` of a point of `𝔸`. Since `χ(X_μ(z_1)) = 0` (Cayley–Hamilton), `χ(x) ∈ I(z_1)`. At a point
of `Π°` with `h ≠ 0`, `χ(X)` is invertible, its inverse is a polynomial `r(χ(X))`, and
`1 - r(χ) χ` lies in the annihilator `I(z_2)` of `ℂ^S`; so `1 ∈ I(z_1) + I(z_2)`
(`mem_piDis_of_hPoly`). At the point of `Π°_dis` given by `exists_unionSet_point`, with the
`x`-coordinates of the points of `z_1` different from those of `z_2`, `χ(t) ≠ 0` at the
`x`-coordinates `t` of the points of `z_2`, so `χ(x)` is invertible modulo `I(z_2)` and `h ≠ 0`
(`exists_piDis_hPoly`).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace DenseOpen

open Window ChartBasis OpenPoint DensePoints

noncomputable section

/-! ## Matrices -/

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of an invertible matrix `M` is a polynomial in `M` (Cayley–Hamilton). -/
theorem exists_inv_poly {M : Matrix n n ℂ} (hM : M.det ≠ 0) :
    ∃ r : Polynomial ℂ, Polynomial.aeval M r * M = 1 := by
  set χ := M.charpoly with hχ
  have hc : χ.coeff 0 ≠ 0 := by
    intro h
    apply hM
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h, mul_zero]
  have h0 : Polynomial.aeval M χ = 0 := Matrix.aeval_self_charpoly M
  rw [← Polynomial.divX_mul_X_add χ, map_add, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C] at h0
  refine ⟨Polynomial.C (-(χ.coeff 0)⁻¹) * χ.divX, ?_⟩
  rw [map_mul, Polynomial.aeval_C, mul_assoc, eq_neg_of_add_eq_zero_left h0, mul_neg,
    ← map_mul, ← map_neg, neg_mul, neg_neg, inv_mul_cancel₀ hc, map_one]

/-- The characteristic polynomial `χ_A` of a square matrix `A` takes at `t ∈ ℂ` the value
`det(t · 1 - A)`. -/
theorem eval_charpoly (A : Matrix n n ℂ) (t : ℂ) :
    Polynomial.eval t A.charpoly = (Matrix.scalar n t - A).det := by
  rw [Matrix.charpoly, eval_det, Matrix.matPolyEquiv_charmatrix, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

theorem algebraMap_eq_scalar (t : ℂ) : algebraMap ℂ (Matrix n n ℂ) t = Matrix.scalar n t := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  rfl

/-- `φ(p(G)) = p^φ(G^φ)` for a homomorphism `φ` of the coefficients. -/
theorem mapMatrix_aeval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : Matrix n n R) (p : Polynomial R) :
    φ.mapMatrix (Polynomial.aeval G p) = Polynomial.aeval (G.map φ) (p.map φ) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext r i j
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs <;> simp

end Matrices

/-! ## The polynomial `h` -/

section HPoly

variable (μ ν lam : YoungDiagram)

/-- The matrix `X_μ(z_1)` with entries in the polynomial ring of `𝔸`. -/
def genA : Matrix (Cell μ) (Cell μ) (MvPolynomial (AVar μ ν lam) ℂ) :=
  mulMat μ (zOne μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ)) .x

/-- **The polynomial `h` on `𝔸`**: `det χ(X)`, where `χ` is the characteristic polynomial of
`X_μ(z_1)` and `X` is the matrix of `x` on `ℂ^S` of the point of `𝔸`. -/
def hPoly : MvPolynomial (AVar μ ν lam) ℂ :=
  (Polynomial.aeval (xyM μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) .x)
    (genA μ ν lam).charpoly).det

variable {μ ν lam}

theorem eval_hPoly (y : AVar μ ν lam → ℂ) :
    eval y (hPoly μ ν lam) =
      (Polynomial.aeval (xyM μ ν lam y .x) (mulMat μ (zOne μ ν lam y) .x).charpoly).det := by
  have hz : (⇑(eval y) ∘ zOne μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ)) =
      zOne μ ν lam y := by
    funext v
    simp [zOne]
  rw [hPoly, RingHom.map_det, mapMatrix_aeval, ← Matrix.charpoly_map, genA,
    ChartNum.map_mulMat, ChartNum.map_xyM, ChartNum.eval_comp_X, hz]

/-- For commuting matrices `A`, `B` and a polynomial `p` in one variable, the evaluation at
`(A, B)` of the polynomial `p(x)` of `ℂ[x, y]` is `p(A)`. -/
theorem evalHom_aeval_X0 {S : Type*} [Fintype S] [DecidableEq S] {A B : Matrix S S ℂ}
    (h : Commute A B) (p : Polynomial ℂ) :
    evalHom h (Polynomial.aeval (X 0 : Plane) p) = Polynomial.aeval A p := by
  rw [← Polynomial.aeval_algHom_apply, evalHom_X0]

theorem eval_aeval_X0 (q : Fin 2 → ℂ) (p : Polynomial ℂ) :
    eval q (Polynomial.aeval (X 0 : Plane) p) = Polynomial.eval (q 0) p := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval q : Plane →ₐ[ℂ] ℂ) (X 0) p
  rw [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [h, ← MvPolynomial.coe_aeval_eq_eval]
  rfl

/- Proof (source). Note lines 736–740 ("$\Pi^\circ_{\rm dis}$ is open in $\Pi^\circ$"), with a
different criterion. In TeX: let $y\in\Pi^\circ$ with $h(y)=\det\chi(X)\neq0$, $\chi$ the
characteristic polynomial of $X_\mu(z_1)$. By Cayley--Hamilton $\chi(X_\mu(z_1))=0$, so
$\chi(x)\in I(z_1)$. The matrix $M:=\chi(X)$ is invertible, so $r(M)M=1$ for a polynomial $r$
(`exists_inv_poly`). For $q:=r(\chi(x))\in R$, $(1-q\chi(x))(X,Y)=1-r(M)M=0$, so
$1-q\chi(x)\in I(z_2)$, the annihilator of $\mathbb C^S$ ($y\in\Pi^\circ$). Hence
$1=q\chi(x)+(1-q\chi(x))\in I(z_1)+I(z_2)$.

Departure: the note shows that $\Pi^\circ_{\rm dis}$ is open in $\Pi^\circ$ through the
injectivity of $s\mapsto(Xs-sX_\mu(z_1),Ys-sY_\mu(z_1))$. Here only the open subset $h\neq0$ of
$\Pi^\circ$ is used, which lies in $\Pi^\circ_{\rm dis}$ and meets it (`exists_piDis_hPoly`); the
proof of the proposition needs no more. -/
/-- Every point of `Π°` at which `h ≠ 0` lies in `Π°_dis`. -/
theorem mem_piDis_of_hPoly {y : AVar μ ν lam → ℂ} (hy : y ∈ piOSet μ ν lam)
    (hh : eval y (hPoly μ ν lam) ≠ 0) : y ∈ piDisSet μ ν lam := by
  refine ⟨hy, ?_⟩
  rw [eval_hPoly] at hh
  have hz1 : IsChartPoint μ (zOne μ ν lam y) := hy.2.1
  obtain ⟨hc, -, -, hann⟩ := hy.2.2.2
  have hXY : Commute (xyM μ ν lam y .x) (xyM μ ν lam y .y) := hc
  have hann' : pointIdeal ν (zTwo μ ν lam y) = RingHom.ker (evalHom hXY) :=
    hann.trans (span_eq_ker (M := xyM μ ν lam y) hXY)
  set A := mulMat μ (zOne μ ν lam y) .x
  set f : Plane := Polynomial.aeval (X 0 : Plane) A.charpoly
  have hf1 : f ∈ pointIdeal μ (zOne μ ν lam y) := by
    rw [pointIdeal_eq_ker hz1, RingHom.mem_ker]
    have hz1' : Commute A (mulMat μ (zOne μ ν lam y) .y) := hz1
    show evalHom hz1' (Polynomial.aeval (X 0 : Plane) A.charpoly) = 0
    rw [evalHom_aeval_X0]
    exact Matrix.aeval_self_charpoly A
  obtain ⟨r, hr⟩ := exists_inv_poly hh
  set q : Plane := Polynomial.aeval f r
  have hq : evalHom hXY q = Polynomial.aeval (Polynomial.aeval (xyM μ ν lam y .x) A.charpoly) r := by
    rw [← Polynomial.aeval_algHom_apply, evalHom_aeval_X0]
  have h2 : 1 - q * f ∈ pointIdeal ν (zTwo μ ν lam y) := by
    rw [hann', RingHom.mem_ker, map_sub, map_one, map_mul, hq, evalHom_aeval_X0, hr, sub_self]
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : Plane) = q * f + (1 - q * f) := by ring
  rw [h1]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ q hf1)) (Ideal.mem_sup_right h2)

/- Proof (source). Note lines 740–745 ("It is not empty"), with the polynomial $h$. In TeX: let
$(z_1,z_2,z_3)\in\mathfrak L^\circ_T$ be the point of `exists_unionSet_point`: $I(z_1)$ and
$I(z_2)$ are the vanishing ideals of finite sets of points $P_1$, $P_2$ whose matrices of values
of the monomials of $\mu$ and of $\nu$ are invertible, and no point of $P_1$ has the
$x$-coordinate of a point of $P_2$. Then $y:=\Psi(z_1,z_2,z_3,1)\in\Pi^\circ_{\rm dis}$
(Proposition 2.3(iv)). At $y$ the matrix $X_\mu(z_1)$ is $A:=X_\mu(z_1)$, and $I(z_2)$ is the
annihilator of $\mathbb C^S$ under $X,Y$. Let $t$ be the $x$-coordinate of a point of $P_2$. The
polynomial $t-x$ has no zero on $P_1$, so it is invertible modulo $I(z_1)$ (`exists_inv_mod`),
and $t-A$ is invertible; so $\chi(t)=\det(t-A)\neq0$. Hence $\chi(x)$ has no zero on $P_2$, it is
invertible modulo $I(z_2)$, and $\chi(X)$ is invertible: $h(y)\neq0$. -/
/-- For `μ ⊆ λ`, `(0, 0) ∈ μ` and `|λ| = |μ| + |ν|`, the polynomial `h = hPoly` is not `0` at
some point of `Π°_dis`. -/
theorem exists_piDis_hPoly (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells)
    (hsize : lam.size = μ.size + ν.size) : ∃ y ∈ piDisSet μ ν lam, eval y (hPoly μ ν lam) ≠ 0 := by
  obtain ⟨z, P1, P2, hz, hI1, hI2, hV1, hV2, hx⟩ := exists_unionSet_point hsize
  set x : LVar μ ν lam → ℂ := Sum.elim z 0 with hxdef
  have hg : gOf μ ν lam x = 1 := by
    rw [gOf, add_eq_left]
    ext k l
    rfl
  have hxU : x ∈ unionGL μ ν lam := ⟨hz, by rw [hg, Matrix.det_one]; exact one_ne_zero⟩
  have hy := ChartNum.psi_mem_piDis nestedChart hle h0 hxU
  refine ⟨psiMap μ ν lam x, hy, ?_⟩
  set y := psiMap μ ν lam x
  rw [eval_hPoly]
  have hz1 : IsChartPoint μ (comp1 z) := hz.1
  have hz1' : Commute (mulMat μ (comp1 z) .x) (mulMat μ (comp1 z) .y) := hz1
  obtain ⟨hc, -, -, hann⟩ := hy.1.2.2.2
  have hXY : Commute (xyM μ ν lam y .x) (xyM μ ν lam y .y) := hc
  have hI2' : MvPolynomial.vanishingIdeal ℂ (Set.range P2) = RingHom.ker (evalHom hXY) :=
    hI2.symm.trans (hann.trans (span_eq_ker (M := xyM μ ν lam y) hXY))
  have hI1' : MvPolynomial.vanishingIdeal ℂ (Set.range P1) = RingHom.ker (evalHom hz1') :=
    hI1.symm.trans (pointIdeal_eq_ker hz1)
  show (Polynomial.aeval (xyM μ ν lam y .x) (mulMat μ (comp1 z) .x).charpoly).det ≠ 0
  set A := mulMat μ (comp1 z) .x
  -- `χ_A(t) ≠ 0` at the `x`-coordinates `t` of the points of `P_2`
  have hchi : ∀ j, Polynomial.eval (P2 j 0) A.charpoly ≠ 0 := by
    intro j
    rw [eval_charpoly]
    obtain ⟨u, hu⟩ := exists_inv_mod P1 (Equiv.refl _) hV1 (C (P2 j 0) - X 0) (fun i => by
      rw [map_sub, eval_C, eval_X]
      exact sub_ne_zero.mpr (hx i j).symm)
    rw [hI1', RingHom.mem_ker, map_sub, map_mul, map_one, map_sub, evalHom_X0,
      sub_eq_zero] at hu
    have hC : evalHom hz1' (C (P2 j 0)) = Matrix.scalar (Cell μ) (P2 j 0) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, algebraMap_eq_scalar]
    rw [hC] at hu
    intro h0'
    have := congrArg Matrix.det hu
    rw [Matrix.det_mul, h0', zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨u, hu⟩ := exists_inv_mod P2 (Equiv.refl _) hV2 (Polynomial.aeval (X 0 : Plane) A.charpoly)
    (fun j => by rw [eval_aeval_X0]; exact hchi j)
  rw [hI2', RingHom.mem_ker, map_sub, map_mul, map_one, evalHom_aeval_X0, sub_eq_zero] at hu
  intro h0'
  have := congrArg Matrix.det hu
  rw [Matrix.det_mul, h0', zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end HPoly

/- Proof (source). Note, proof of Proposition 5.2, third paragraph (lines 736–746): from
`mem_piDis_of_hPoly` and `exists_piDis_hPoly`, whose Proof (source) blocks give the arguments and
the departure from the note. -/
/-- **`Π°_dis` contains a nonempty open subset of `Π°`**: the points of `Π°` with `h ≠ 0`. -/
theorem piDisOpen : PiDisOpen := fun μ ν lam hle h0 hsize =>
  ⟨hPoly μ ν lam, fun _ hy hh => mem_piDis_of_hPoly hy hh, exists_piDis_hPoly hle h0 hsize⟩

end

end DenseOpen

end WGA

end UnionCorr
