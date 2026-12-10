import StanleyConj.KTTSchurTCStrip

/-!
# `SchurTCw`: the tangent cone of `Y_s` at `y_T` for a vertical strip

Proves `schurTCw : UnionCorr.Zeta.SchurTCw` (the statement is in `ZetaLink.lean`): for a vertical
strip, the tangent cone of `Y_s` at the point `y_T` is isomorphic to the product of the tangent
cone of `Y_n` at `0` and an affine space, by a linear map that is equivariant for the torus `𝕋`,
with the weights of the free factor. It is Lemma 2.2 of `ktt_tangent_cones_note.tex` at `y_T`, in
the form for tangent cones.

**Sources.** `ktt_tangent_cones_note.tex` (version of 8 December 2026), Lemma 2.2 and the proof of
Theorem 2.3, which are ours and unpublished.

* `GenTCMaps.lean`: tangent cones under polynomial maps;
* `KTTSchurTCBlock.lean`, `KTTSchurTCForm.lean`: the Schur complement map at the points;
* `KTTSchurTCMaps.lean`: the map and its inverse as polynomial maps, and the tangent cone at a
  point with `B₁₁ = 1`;
* `KTTSchurTCStrip.lean`: the point `y_T` in blocks;
* this file: the weights, the character of the free factor and the statement.
-/

open Matrix MvPolynomial Geo

namespace UnionCorr

namespace KTT

noncomputable section

open Classical Zeta

section Weights

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (stripCols μ lam).card = n) {s : ℕ}
  (ι : Window.Skew μ lam ≃ Fin s)

theorem cellWt_eq (c : ℕ × ℕ) : cellWt c = wt2 c.2 c.1 := rfl

/-- The weight of the entry of `B` in row `j` and column `i`: `ε₂ + d_i - d_j`, with `d_i` the degree
`cellWt` of the box `ι⁻¹ i`. -/
theorem hookHom_wY_B (j i : Fin s) :
    hookHom μ lam ι (wY (.c (.B j i))) =
      wt2 0 1 + cellWt (ι.symm i).1 + -cellWt (ι.symm j).1 := by
  show hookHom μ lam ι (bet - tt i j) = _
  have h11 : wt2 1 1 = wt2 1 0 + wt2 0 1 := by
    rw [wt2_add]
    norm_num
  rw [_root_.map_sub, tt, _root_.map_add, hookHom, gHom_bet, gHom_row, gHom_col, h11]
  abel

theorem hookHom_tt (i j : Fin s) :
    hookHom μ lam ι (tt i j) = wt2 1 0 + cellWt (ι.symm j).1 + -cellWt (ι.symm i).1 := by
  rw [tt, _root_.map_add, hookHom, gHom_row, gHom_col]
  abel

theorem hookHom_bet : hookHom μ lam ι (bet : Wt s) = wt2 1 1 := by
  rw [hookHom, gHom_bet]

theorem stripHom_bet : stripHom μ lam hn (bet : Wt n) = wt2 1 1 := by
  rw [stripHom, gHom_bet]

theorem hookHom_hookLp : hookHom μ lam ι (hookLp s) = wt2 1 (1 - (s : ℤ)) := by
  have h1 : ∀ i : Fin s, hookHom μ lam ι (tt i i) = wt2 1 0 := fun i => by
    rw [hookHom_tt]
    abel
  rw [hookLp, _root_.map_sub, map_sum, map_zsmul, hookHom_bet, Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul, wt2_zsmul, wt2_zsmul,
    sub_eq_add_neg, wt2_neg, wt2_add]
  congr 1 <;> ring

/-- The characters `stripHom` are those of `hookHom` on the block `22`: the entry of `A` in the
row of the last box of the column `i` and the column of the first box of the column `j`. -/
theorem hookHom_tt_strip (i j : Fin n) :
    hookHom μ lam ι (tt ((eCol μ lam hn ι).symm (Sum.inr i)) ((eRow μ lam hn ι).symm (Sum.inr j))) =
      stripHom μ lam hn (tt i j) := by
  have hlt := stripCol_lt μ lam hn i
  rw [hookHom_tt, eCol_symm_inr, eRow_symm_inr, tt, _root_.map_add, stripHom, gHom_row, gHom_col,
    cellWt_eq, cellWt_eq]
  show wt2 1 0 + wt2 (stripCol μ lam hn j) (μ.colLen (stripCol μ lam hn j)) +
    -wt2 (stripCol μ lam hn i) ((lam.colLen (stripCol μ lam hn i) - 1 : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by omega), Nat.cast_one, wt2_add, add_comm]
  congr 2 <;> ring

end Weights

/-! ## The free factor -/

section Free

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (stripCols μ lam).card = n) {s : ℕ}
  (ι : Window.Skew μ lam ≃ Fin s)

/-- The weights of the free coordinates: those of the entries of `B₁₁`, `B₁₂`, `B₂₁`. -/
def freeWt : FreeIdx (s - n) n → TBasis →₀ ℤ
  | Sum.inl (a, b) => hookHom μ lam ι
      (wY (.c (.B ((eRow μ lam hn ι).symm (Sum.inl a)) ((eCol μ lam hn ι).symm (Sum.inl b)))))
  | Sum.inr (Sum.inl (a, i)) => hookHom μ lam ι
      (wY (.c (.B ((eRow μ lam hn ι).symm (Sum.inl a)) ((eCol μ lam hn ι).symm (Sum.inr i)))))
  | Sum.inr (Sum.inr (i, a)) => hookHom μ lam ι
      (wY (.c (.B ((eRow μ lam hn ι).symm (Sum.inr i)) ((eCol μ lam hn ι).symm (Sum.inl a)))))

/-- The inversion `conj` of characters sends `e^w` to `e^{-w}`. -/
theorem conj_ex' (w : TBasis →₀ ℤ) : conj (ex w) = ex (-w) := by
  simp [conj, ex, Finsupp.mapDomain_single]

/-- `Σ_i e^{cellWt(ι⁻¹ i)} = Q_W`: the character `Q_W = qChar (λ/μ)` of the boxes of `λ/μ`, as a sum
over their numbering `ι`. -/
theorem sum_ex_boxes :
    ∑ i : Fin s, ex (cellWt (ι.symm i).1) = qChar (lam.cells \ μ.cells) := by
  rw [Equiv.sum_comp ι.symm (fun b : Window.Skew μ lam => ex (cellWt b.1))]
  exact Finset.sum_coe_sort (lam.cells \ μ.cells) (fun c => ex (cellWt c))

theorem sum_ex_neg_boxes :
    ∑ i : Fin s, ex (-cellWt (ι.symm i).1) = conj (qChar (lam.cells \ μ.cells)) := by
  rw [← sum_ex_boxes μ lam ι, Table.conj_sum]
  exact Finset.sum_congr rfl fun i _ => (conj_ex' _).symm

theorem qChar_lastBoxes :
    qChar (lastBoxes μ lam hn) = ∑ i : Fin n, ex (cellWt (lastBox μ lam hn i).1) := by
  rw [qChar, lastBoxes,
    Finset.sum_image fun a _ b _ h => Link.compCol_inj μ lam hn (Prod.mk.inj h).2]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  show ex (cellWt (lam.colLen (compCol μ lam hn i.rev) - 1, compCol μ lam hn i.rev)) =
    ex (cellWt ((lastRow μ lam hn i.rev).toNat, compCol μ lam hn i.rev))
  rw [Link.lastRow_toNat]

theorem qChar_firstBoxes :
    qChar (firstBoxes μ lam hn) = ∑ i : Fin n, ex (cellWt (firstBox μ lam hn i).1) := by
  rw [qChar, firstBoxes,
    Finset.sum_image fun a _ b _ h => Link.compCol_inj μ lam hn (Prod.mk.inj h).2]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  show ex (cellWt (μ.colLen (compCol μ lam hn i.rev), compCol μ lam hn i.rev)) =
    ex (cellWt ((firstRow μ lam hn i.rev).toNat, compCol μ lam hn i.rev))
  rw [Link.firstRow_toNat]

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Theorem 2.3:

The entries of
$B_{11}$ minus their values at $y_T$, and those of $B_{12}$, $B_{21}$, are coordinates of
$\CC^M$ on which $\TT$ acts by characters.

The note does not write the character. By its Lemma 2.1 $\deg B_{kl}=\et+e_l-e_k$,
so the character of all entries of $B$ is $v\,Q_W\,\overline{Q_W}$, and the entries of $B_{22}$,
in the rows of the first boxes and the columns of the last boxes, have the character
$v\,Q_L\,\overline{Q_F}$. -/
/-- **The character of the free factor**: `Σ_x e^{freeWt x} = v (Q_W conj Q_W - Q_L conj Q_F)`, with
`v = e^{ε₂}`, `Q_W`, `Q_L`, `Q_F` the characters of all the boxes of `λ/μ`, of the last boxes and
of the first boxes of its columns, and `conj` the inversion of characters. -/
theorem sum_ex_freeWt :
    ∑ x : FreeIdx (s - n) n, ex (freeWt μ lam hn ι x) =
      ex (wt2 0 1) * (qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells)) -
        qChar (lastBoxes μ lam hn) * conj (qChar (firstBoxes μ lam hn))) := by
  set G : Fin (s - n) ⊕ Fin n → Fin (s - n) ⊕ Fin n → Char := fun x y =>
    ex (hookHom μ lam ι (wY (.c (.B ((eRow μ lam hn ι).symm x) ((eCol μ lam hn ι).symm y)))))
    with hG
  have hGe : ∀ x y, G x y = ex (wt2 0 1) *
      (ex (cellWt (ι.symm ((eCol μ lam hn ι).symm y)).1) *
        ex (-cellWt (ι.symm ((eRow μ lam hn ι).symm x)).1)) := by
    intro x y
    rw [hG]
    simp only
    rw [hookHom_wY_B, Table.ex_mul, Table.ex_mul, add_assoc]
  -- the sum over all entries of `B`
  have hall : ∑ x, ∑ y, G x y = ex (wt2 0 1) *
      (qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells))) := by
    simp_rw [hGe]
    rw [← sum_ex_neg_boxes μ lam ι, ← sum_ex_boxes μ lam ι,
      ← Equiv.sum_comp (eCol μ lam hn ι).symm (fun i => ex (cellWt (ι.symm i).1)),
      ← Equiv.sum_comp (eRow μ lam hn ι).symm (fun i => ex (-cellWt (ι.symm i).1)),
      Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  -- the sum over the entries of `B₂₂`
  have h22 : ∑ i : Fin n, ∑ j : Fin n, G (Sum.inr i) (Sum.inr j) = ex (wt2 0 1) *
      (qChar (lastBoxes μ lam hn) * conj (qChar (firstBoxes μ lam hn))) := by
    simp_rw [hGe, eCol_symm_inr, eRow_symm_inr]
    rw [qChar_lastBoxes, qChar_firstBoxes, Table.conj_sum, Finset.sum_mul_sum, Finset.mul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_ex']
  have hsplit : ∑ x, ∑ y, G x y =
      ∑ x : FreeIdx (s - n) n, ex (freeWt μ lam hn ι x) +
        ∑ i : Fin n, ∑ j : Fin n, G (Sum.inr i) (Sum.inr j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [freeWt, hG]
    abel
  rw [mul_sub, ← hall, ← h22, hsplit, add_sub_cancel_right]

end Free

end

end KTT

namespace Zeta

open KTT Classical

/- Proof (source). `ktt_tangent_cones_note.tex`, Lemma 2.2 and the proof of
Theorem 2.3:

If $\varrho\ge1$, apply
Lemma~\ref{lem:schur} with $\mathsf R$, $\mathsf C$: the point $y_T$ has
$\det B_{11}=\pm1$, and its image is $(0,B_{11},0,0)$ with $0\in\CC^{2n^2+2}$, because
$A=0$, $a_p=b_p=0$ and $B_{12},B_{21},B_{22}$ vanish. [...] For $n\ge2$ it lies in $Y_n$, so
$y_T\in Y_s$ and
$(Y_s,y_T)\cong(Y_n,0)\times(\GL_\varrho,B_{11})\times(\CC^{2\varrho n},0)$.

The degrees. The torus $\TT$ acts through $\varphi_T$, that is, with $e_k\mapsto d_k$,
the degree of the box $k$. The maps of Lemmas~\ref{lem:model} and~\ref{lem:schur} are
homogeneous. The coordinate $a_{ij}$ of $Y_n$ is the entry of $A$ in the row of $l_i$ and
the column of $f_j$, of degree $\eo+\deg f_j-\deg l_i$, which is \eqref{eq:tij}; the
coordinate $b_{ji}$ is the entry of $B_{22}-B_{21}B_{11}^{-1}B_{12}$ in the row of $f_j$
and the column of $l_i$, of degree $\et+\deg l_i-\deg f_j=\eo+\et-t_{ij}(T)$. The function
$\det B_{11}$ is homogeneous, [...] and it has the value $\pm1$
at the fixed point $y_T$, so its degree is $0$ under $\varphi_T$, and
$b_p/\det B_{11}$ has the degree $(-1,s-1)$ of $b_p$; this is $-h_p$ at the characters
\eqref{eq:tij}, because $\sum_it_{ii}(T)-(n-1)(\eo+\et)=\eo-(s-1)\et$. The entries of
$B_{11}$ minus their values at $y_T$, and those of $B_{12}$, $B_{21}$, are coordinates of
$\CC^M$ on which $\TT$ acts by characters.

The Lean proof departs from the note in three places. (1) The case $\varrho = 0$ is not treated
apart. (2) The rows $\mathsf R$ are numbered so that the block $B_{11}$ of $Y_T$ is the identity
matrix (`KTTSchurTCStrip.lean`). (3) The isomorphism of tangent cones is not obtained from an
isomorphism of germs: `BasePt.schurTC_comap` (`KTTSchurTCMaps.lean`) shows that the tangent cone
ideal at $y_T$ is the preimage of the tangent cone ideal of $Y_n\times\CC^d$ at $0$ under the
substitution `psi`, the linear part of the inverse map, which maps $a_p$, $b_p$ to
$\epsilon a_p$, $\epsilon b_p$, the entries of $A_{22}$, $B_{22}$ to the coordinates of $Y_n$,
the entries of $B_{11}$, $B_{12}$, $B_{21}$ to the free coordinates and the other entries of $A$
to $0$. The isomorphism `e` is induced by `psi`, so it maps each coordinate to a coordinate, a
coordinate times $\epsilon$, or $0$, and the weights are compared coordinate by coordinate. -/
/-- **Lemma 2.2 of `ktt_tangent_cones_note.tex` at `y_T`, for tangent cones, with weights**
(`SchurTCw`): for a vertical strip `λ/μ` of `s = k + 2` boxes in `n ≥ 2` columns and `ϱ = s - n`,
`TC(Y_s, y_T) ≅ TC(Y_n, 0) × ℂ^{ϱ² + 2ϱn}` by a linear isomorphism, equivariant for `hookHom` on
`Y_s` and `stripHom` on `Y_n`, where the weights `L` of the free factor have the character
`v (Q_W conj(Q_W) - Q_L conj(Q_F))`: `v = e^{ε₂}`, `Q_W`, `Q_L`, `Q_F` the characters of all the
boxes of `λ/μ`, of the last boxes and of the first boxes of its columns, and `conj` the inversion
of characters. -/
theorem schurTCw : SchurTCw := by
  intro μ lam k n hn hn2 hs hsize ι
  have hp := basePt_yPtY μ lam hn ι hs
  let fr : FreeIdx (k + 2 - n) n ≃ Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring)
  obtain ⟨hT, hsurj⟩ := hp.schurTC_comap fr hn2
  obtain ⟨e, he⟩ := exists_quotEquiv _ _ (psi (eRow μ lam hn ι) (eCol μ lam hn ι) fr) hT hsurj
  refine ⟨fun q => freeWt μ lam hn ι (fr.symm q), e, ?_, ?_, ?_⟩
  · intro v
    exact ⟨psiY (eRow μ lam hn ι) (eCol μ lam hn ι) fr v, psiY_homogeneous fr v, by
      rw [he, psi_X]⟩
  · rw [Equiv.sum_comp fr.symm (fun x => ex (freeWt μ lam hn ι x))]
    exact sum_ex_freeWt μ lam hn ι
  · intro v
    refine ⟨psiY (eRow μ lam hn ι) (eCol μ lam hn ι) fr v, ?_, by rw [he, psi_X]⟩
    set w := wYL (stripHom μ lam hn) (fun q => freeWt μ lam hn ι (fr.symm q)) with hw
    have hX : ∀ u, IsWeightedHomogeneous w (X u : QN n ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n))
        (w u) := fun u => isWeightedHomogeneous_X ℂ w u
    have hCX : ∀ u, IsWeightedHomogeneous w
        (C (epsC (eRow μ lam hn ι) (eCol μ lam hn ι)) * X u :
          QN n ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n)) (w u) := fun u => by
      have := (isWeightedHomogeneous_C w (epsC (eRow μ lam hn ι) (eCol μ lam hn ι))).mul (hX u)
      rwa [zero_add] at this
    have hLp : hookHom μ lam ι (hookLp (k + 2)) = stripHom μ lam hn (hookLp n) := by
      rw [hookHom_hookLp, stripHookLp μ lam n hn hs]
      congr 2
      rw [hsize]
      simp
    have hbet : hookHom μ lam ι (bet : Wt (k + 2)) = stripHom μ lam hn (bet : Wt n) := by
      rw [hookHom_bet, stripHom_bet]
    show IsWeightedHomogeneous w (psiY (eRow μ lam hn ι) (eCol μ lam hn ι) fr v)
      (hookHom μ lam ι (wY v))
    rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · have e1 : hookHom μ lam ι (wY (YCoord.ap : YCoord (k + 2))) = w (Sum.inl .ap) := by
        show hookHom μ lam ι (hookLp (k + 2) + bet) = stripHom μ lam hn (hookLp n + bet)
        rw [_root_.map_add, _root_.map_add, hLp, hbet]
      rw [e1]
      exact hCX _
    · simp only [psiY]
      rcases hx : eCol μ lam hn ι i with a | i' <;> rcases hy : eRow μ lam hn ι j with b | j'
      · exact isWeightedHomogeneous_zero ℂ w _
      · exact isWeightedHomogeneous_zero ℂ w _
      · exact isWeightedHomogeneous_zero ℂ w _
      · have hi : i = (eCol μ lam hn ι).symm (Sum.inr i') := by
          rw [← hx, Equiv.symm_apply_apply]
        have hj : j = (eRow μ lam hn ι).symm (Sum.inr j') := by
          rw [← hy, Equiv.symm_apply_apply]
        have e1 : hookHom μ lam ι (wY (YCoord.c (Coord.A i j))) =
            w (Sum.inl (.c (.A i' j'))) := by
          show hookHom μ lam ι (tt i j) = stripHom μ lam hn (tt i' j')
          rw [hi, hj, hookHom_tt_strip]
        rw [e1]
        exact hX _
    · simp only [psiY]
      rcases hy : eRow μ lam hn ι j with a | j' <;> rcases hx : eCol μ lam hn ι i with b | i'
      · have hi : i = (eCol μ lam hn ι).symm (Sum.inl b) := by
          rw [← hx, Equiv.symm_apply_apply]
        have hj : j = (eRow μ lam hn ι).symm (Sum.inl a) := by
          rw [← hy, Equiv.symm_apply_apply]
        have e1 : hookHom μ lam ι (wY (YCoord.c (Coord.B j i))) =
            w (Sum.inr (fr (Sum.inl (a, b)))) := by
          show _ = freeWt μ lam hn ι (fr.symm (fr (Sum.inl (a, b))))
          rw [Equiv.symm_apply_apply, hi, hj]
          rfl
        rw [e1]
        exact hX _
      · have hi : i = (eCol μ lam hn ι).symm (Sum.inr i') := by
          rw [← hx, Equiv.symm_apply_apply]
        have hj : j = (eRow μ lam hn ι).symm (Sum.inl a) := by
          rw [← hy, Equiv.symm_apply_apply]
        have e1 : hookHom μ lam ι (wY (YCoord.c (Coord.B j i))) =
            w (Sum.inr (fr (Sum.inr (Sum.inl (a, i'))))) := by
          show _ = freeWt μ lam hn ι (fr.symm (fr (Sum.inr (Sum.inl (a, i')))))
          rw [Equiv.symm_apply_apply, hi, hj]
          rfl
        rw [e1]
        exact hX _
      · have hi : i = (eCol μ lam hn ι).symm (Sum.inl b) := by
          rw [← hx, Equiv.symm_apply_apply]
        have hj : j = (eRow μ lam hn ι).symm (Sum.inr j') := by
          rw [← hy, Equiv.symm_apply_apply]
        have e1 : hookHom μ lam ι (wY (YCoord.c (Coord.B j i))) =
            w (Sum.inr (fr (Sum.inr (Sum.inr (j', b))))) := by
          show _ = freeWt μ lam hn ι (fr.symm (fr (Sum.inr (Sum.inr (j', b)))))
          rw [Equiv.symm_apply_apply, hi, hj]
          rfl
        rw [e1]
        exact hX _
      · have hi : i = (eCol μ lam hn ι).symm (Sum.inr i') := by
          rw [← hx, Equiv.symm_apply_apply]
        have hj : j = (eRow μ lam hn ι).symm (Sum.inr j') := by
          rw [← hy, Equiv.symm_apply_apply]
        have e1 : hookHom μ lam ι (wY (YCoord.c (Coord.B j i))) =
            w (Sum.inl (.c (.B j' i'))) := by
          show hookHom μ lam ι (bet - tt i j) = stripHom μ lam hn (bet - tt i' j')
          rw [_root_.map_sub, _root_.map_sub, hbet, hi, hj, hookHom_tt_strip]
        rw [e1]
        exact hX _
    · have e1 : hookHom μ lam ι (wY (YCoord.c Coord.Bp : YCoord (k + 2))) =
          w (Sum.inl (.c .Bp)) := by
        show hookHom μ lam ι (-hookLp (k + 2)) = stripHom μ lam hn (-hookLp n)
        rw [_root_.map_neg, _root_.map_neg, hLp]
      rw [e1]
      exact hCX _

end Zeta

end UnionCorr
