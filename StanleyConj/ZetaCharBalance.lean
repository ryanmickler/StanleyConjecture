import StanleyConj.GenTanChar
import StanleyConj.ZetaClass

/-!
# The balance of characters `CharBalance`

`charBalance : CharBalance` (defined in `ZetaClass.lean`): for an L-shaped triple
`T = (μ, (2, 1^k); λ)`, the character of `V_T ⊕ gl_s` is the sum of the characters of the free
factor of `WindowGermTCw`, of `ℂ^{s-1}` (`stairL`), of `V'_n ⊕ ℂ` through `stripHom`, of the free
factor of `SchurTCw`, and of formula (E).

It follows from `tanChar_eq` for `μ` and `λ`, from the tangent weights of `(2, 1^k)`
(`tangentWts_hook21`) and from the weights of `V'_n ⊕ ℂ` through `stripHom`.

Notation: `s = k + 2 = |λ/μ|`, `u = e^{ε₁}`, `v = e^{ε₂}`, `M a b = u^a v^b`, and
`Q_X = Σ_{b ∈ X} e^{d(b)}` (`qChar X`) for a set of boxes `X`, with `d(b) = cellWt b`. `W = λ/μ`,
and `F`, `L` are the sets of the first and the last boxes of the components (`firstBoxes`,
`lastBoxes`). `conj` inverts `u` and `v`.

**Sources.** `stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026,
called the zeta report, "fact 4" of its proof of Theorem 5.1), and `GenTanChar.lean` for
`tanChar_eq`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

namespace Balance

open Classical Table Link

open UnionCorr.Table

noncomputable section

/-! ## Characters -/

theorem conj_ex (w : TBasis →₀ ℤ) : conj (ex w) = ex (-w) := by
  simp [conj, ex, Finsupp.mapDomain_single]

theorem conj_add (χ ψ : Char) : conj (χ + ψ) = conj χ + conj ψ :=
  AddMonoidAlgebra.mapDomain_add _ χ ψ

/-- The character of the tangent weights of `H_{|ρ|}` at `I_ρ` is `tanChar ρ`. -/
theorem tangentWts_char (ρ : YoungDiagram) : ((tangentWts ρ).map ex).sum = tanChar ρ := by
  rw [tangentWts, Multiset.map_bind, Multiset.sum_bind, tanChar, Finset.sum_eq_multiset_sum]
  refine congrArg _ (Multiset.map_congr rfl fun c _ => ?_)
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  rfl

/-- The character of the tangent weights of `(2, 1^k)` (fact 5 of the zeta report):
`u² v^{-k} + u⁻¹ v^{k+1} + v + Σ_{i=1}^{k} u v^{1-i} + u + Σ_{j=1}^{k} v^j`. -/
theorem hook21_char (k : ℕ) :
    ((tangentWts (hook21 k)).map ex).sum =
      M 2 (-(k : ℤ)) + (M (-1) ((k : ℤ) + 1) +
        ((M 0 1 + ∑ i ∈ Finset.Icc 1 k, M 1 (-((i : ℤ) - 1))) +
          (M 1 0 + ∑ j ∈ Finset.Icc 1 k, M 0 1 ^ j))) := by
  rw [StairTC.WeightsAux.tangentWts_hook21]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, M_pow]
  rfl

/-- The character of `gl_s` with the weights of the conjugation is `Q_W conj Q_W`. -/
theorem gl_char (μ lam : YoungDiagram) :
    ∑ p : Window.Skew μ lam × Window.Skew μ lam, ex (Window.glWt μ lam p) =
      qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells)) := by
  have key : ∀ f : ℕ × ℕ → Char, ∑ x : Window.Skew μ lam, f x.1 = ∑ b ∈ lam.cells \ μ.cells, f b :=
    fun f => Finset.sum_coe_sort (lam.cells \ μ.cells) f
  calc ∑ p : Window.Skew μ lam × Window.Skew μ lam, ex (Window.glWt μ lam p)
      = ∑ y : Window.Skew μ lam, ∑ x : Window.Skew μ lam,
          ex (cellWt y.1) * conj (ex (cellWt x.1)) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [conj_ex, ex_mul, Window.glWt, sub_eq_add_neg]
    _ = ∑ b ∈ lam.cells \ μ.cells, ∑ x : Window.Skew μ lam,
          ex (cellWt b) * conj (ex (cellWt x.1)) :=
        key fun b => ∑ x : Window.Skew μ lam, ex (cellWt b) * conj (ex (cellWt x.1))
    _ = ∑ b ∈ lam.cells \ μ.cells, ∑ b' ∈ lam.cells \ μ.cells,
          ex (cellWt b) * conj (ex (cellWt b')) :=
        Finset.sum_congr rfl fun b _ => key fun b' => ex (cellWt b) * conj (ex (cellWt b'))
    _ = qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells)) := by
        rw [qChar, conj_sum, Finset.sum_mul_sum]

/-- The character of the factor `ℂ^{s-1}`, `s = k + 2`: `v + Σ_{i=1}^{k} u v^{-(i-1)}`. -/
theorem stairL_char (k : ℕ) :
    ∑ i : Fin (k + 2 - 1), ex (stairL (k + 2) i) =
      M 0 1 + ∑ i ∈ Finset.Icc 1 k, M 1 (-((i : ℤ) - 1)) := by
  have h := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ex (if j = 0 then wt2 0 1 else wt2 1 (-((j : ℤ) - 1)))) (k + 2 - 1)
  rw [show (∑ i : Fin (k + 2 - 1), ex (stairL (k + 2) i)) = ∑ j ∈ Finset.range (k + 2 - 1),
    ex (if j = 0 then wt2 0 1 else wt2 1 (-((j : ℤ) - 1))) from h,
    show k + 2 - 1 = k + 1 from rfl, Finset.sum_range_succ', if_pos rfl, add_comm]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_neg (Nat.succ_ne_zero j)]
  exact M_congr rfl (by push_cast; ring)

/-! ## The first and the last boxes -/

section Strip

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

theorem qF_eq : qChar (firstBoxes μ lam hn) =
    ∑ i : Fin n, M (KTT.stripCol μ lam hn i) (μ.colLen (KTT.stripCol μ lam hn i)) := by
  rw [qChar_eq, firstBoxes,
    Finset.sum_image fun a _ b _ h => compCol_inj μ lam hn (Prod.mk.inj h).2]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  show M (compCol μ lam hn i.rev) (μ.colLen (compCol μ lam hn i.rev)) =
    M (compCol μ lam hn i.rev) ((firstRow μ lam hn i.rev).toNat)
  rw [firstRow_toNat]

theorem qL_eq : qChar (lastBoxes μ lam hn) =
    ∑ i : Fin n, M (KTT.stripCol μ lam hn i) ((lam.colLen (KTT.stripCol μ lam hn i) : ℤ) - 1) := by
  rw [qChar_eq, lastBoxes,
    Finset.sum_image fun a _ b _ h => compCol_inj μ lam hn (Prod.mk.inj h).2]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  show M (compCol μ lam hn i.rev) ((lam.colLen (compCol μ lam hn i.rev) : ℤ) - 1) =
    M (compCol μ lam hn i.rev) ((lastRow μ lam hn i.rev).toNat)
  refine M_congr rfl ?_
  have h := colLen_lt μ lam hn i.rev
  rw [lastRow_toNat]
  omega

/-- With `c_i = KTT.stripCol i` (components by decreasing column),
`stripHom(t_ij) = (c_j - c_i + 1) ε₁ + (μ'_{c_j} - λ'_{c_i} + 1) ε₂`. -/
theorem stripHom_tt (i j : Fin n) :
    KTT.stripHom μ lam hn (tt i j) =
      wt2 ((KTT.stripCol μ lam hn j : ℤ) - KTT.stripCol μ lam hn i + 1)
        ((μ.colLen (KTT.stripCol μ lam hn j) : ℤ) - lam.colLen (KTT.stripCol μ lam hn i) + 1) := by
  rw [tt, map_add, KTT.stripHom, KTT.gHom_row, KTT.gHom_col, KTT.wt2_neg, KTT.wt2_add]
  congr 1 <;> ring

/-- A sum over the coordinates of `V'_n ⊕ ℂ`. -/
theorem sum_YCoord {A : Type*} [AddCommMonoid A] (n : ℕ) (f : YCoord n → A) :
    ∑ m, f m = f .ap + (f (.c .Bp) + (∑ p : Fin n × Fin n, f (.c (.A p.1 p.2)) +
      ∑ p : Fin n × Fin n, f (.c (.B p.1 p.2)))) := by
  rw [Finset.sum_eq_multiset_sum, StairTC.WeightsAux.univ_YCoord, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Multiset.map_map]
  rfl

/-- The character of `V'_n ⊕ ℂ` through `stripHom`:
`u² v^{-k} + u⁻¹ v^{k+1} + u Q_F conj Q_L + v Q_L conj Q_F`. -/
theorem Y_char (k : ℕ) (hs : KTT.IsVerticalStrip μ lam) (hsize : lam.size = μ.size + (k + 2)) :
    ∑ m : YCoord n, ex (KTT.stripHom μ lam hn (wY m)) =
      M 2 (-(k : ℤ)) + (M (-1) ((k : ℤ) + 1) +
        (M 1 0 * qChar (firstBoxes μ lam hn) * conj (qChar (lastBoxes μ lam hn)) +
          M 0 1 * qChar (lastBoxes μ lam hn) * conj (qChar (firstBoxes μ lam hn)))) := by
  have hp : KTT.stripHom μ lam hn (hookLp n) = wt2 1 (1 - ((k : ℤ) + 2)) := by
    rw [KTT.stripHookLp μ lam n hn hs]
    congr 2
    omega
  have hb : KTT.stripHom μ lam hn (bet : Wt n) = wt2 1 1 := by
    rw [KTT.stripHom, KTT.gHom_bet]
  rw [sum_YCoord]
  congr 1
  · show ex (KTT.stripHom μ lam hn (hookLp n + bet)) = _
    rw [map_add, hp, hb, KTT.wt2_add]
    exact M_congr (by ring) (by ring)
  congr 1
  · show ex (KTT.stripHom μ lam hn (-hookLp n)) = _
    rw [map_neg, hp, KTT.wt2_neg]
    exact M_congr (by ring) (by ring)
  congr 1
  · show ∑ p : Fin n × Fin n, ex (KTT.stripHom μ lam hn (tt p.1 p.2)) = _
    rw [qF_eq, qL_eq, conj_sum, mul_assoc, mul_comm (∑ i : Fin n, _), Finset.sum_mul_sum,
      Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_M, M_mul, M_mul, stripHom_tt]
    exact M_congr (by ring) (by ring)
  · show ∑ p : Fin n × Fin n, ex (KTT.stripHom μ lam hn (bet - tt p.2 p.1)) = _
    rw [qF_eq, qL_eq, conj_sum, mul_assoc, mul_comm (∑ i : Fin n, _), Finset.sum_mul_sum,
      Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_M, M_mul, M_mul, map_sub, hb, stripHom_tt, sub_eq_add_neg, KTT.wt2_neg, KTT.wt2_add]
    exact M_congr (by ring) (by ring)

end Strip

/-! ## The balance -/

/-- The identity of `CharBalance` in a commutative ring, with the characters replaced by
elements `u, v, Tm, …, E` subject to the hypotheses that express them through `u`, `v` and the
`Q`'s. -/
theorem balance_alg {K : Type*} [CommRing K]
    (u v Tm Tn Tl Qm cQm QW cQW Ql cQl QF cQF QL cQL S1 S2 a b G St Y E : K)
    (hm : Tm = cQm + u * v * Qm - (1 - u) * (1 - v) * Qm * cQm)
    (hl : Tl = cQl + u * v * Ql - (1 - u) * (1 - v) * Ql * cQl)
    (hQ : Ql = Qm + QW) (hcQ : cQl = cQm + cQW)
    (hnu : Tn = a + (b + ((v + S1) + (u + S2))))
    (hG : G = QW * cQW) (hSt : St = v + S1)
    (hY : Y = a + (b + (u * QF * cQL + v * QL * cQF)))
    (hE : E = u + S2 + Tm + u * v * QW - (1 - u) * (1 - v) * QW * cQm + u * (1 - v) * QW * cQW -
      u * QF * cQL) :
    Tm + Tn + Tl + G =
      (Tm + (1 - (1 - u) * (1 - v) * Qm) * cQW) + St + Y + v * (QW * cQW - QL * cQF) + E := by
  subst hQ hcQ hnu hG hSt hY hE
  linear_combination hl - hm

/- Proof (source). `stanley/hidden_structure_2/zeta_symmetry_report.md`, proof of Theorem 5.1,
Step 1 (ll. 483--502), gives the five facts and "(E) follows by substitution"; the identity
`CharBalance` itself is stated in `ZetaClass.lean`, not in the report. The Lean proof is the
following.

Write $u=e^{\varepsilon_1}$, $v=e^{\varepsilon_2}$, $\kappa=(1-u)(1-v)$, $W=\lambda/\mu$,
$s=k+2=|W|$, and $c_1,\dots,c_n$ for the columns of $W$, with first boxes $F$ and last boxes $L$:
$Q_F=\sum_iu^{c_i}v^{\mu'_{c_i}}$, $Q_L=\sum_iu^{c_i}v^{\lambda'_{c_i}-1}$.

\emph{Left side.} $ch(V_T)=ch(T_\mu)+ch(T_\nu)+ch(T_\lambda)$ (`tangentWts_char`), and the
weights $d_l-d_k$ of $\mathfrak{gl}_s$ have the character $Q_W\,\conj(Q_W)$ (`gl_char`). For
$\nu=(2,1^k)$ (`hook21_char`, from `tangentWts_hook21`),
$$ch(T_\nu)=u^2v^{-k}+u^{-1}v^{k+1}+v+\sum_{i=1}^{k}uv^{-(i-1)}+u+\sum_{j=1}^{k}v^j .$$

\emph{Right side.} The factor $\mathbb C^{s-1}$ has the character
$v+\sum_{i=1}^{k}uv^{-(i-1)}$ (`stairL_char`). Under the characters (2.2),
$t_{ij}\mapsto(1+c_j-c_i)\varepsilon_1+(\mu'_{c_j}-\lambda'_{c_i}+1)\varepsilon_2$,
$\beta\mapsto\varepsilon_1+\varepsilon_2$, and
$h_p=\sum_it_{ii}-(n-1)\beta\mapsto\varepsilon_1-(s-1)\varepsilon_2$ (`stripHookLp`), so the
coordinates $A_{ij}$, $B_{ji}$, $a_p$, $B_p$ of $V'_n\oplus\mathbb C$, of weights $t_{ij}$,
$\beta-t_{ij}$, $h_p+\beta$, $-h_p$, have the character (`Y_char`)
$$u\,Q_F\conj(Q_L)+v\,Q_L\conj(Q_F)+u^2v^{-k}+u^{-1}v^{k+1}.$$

\emph{The balance} (`balance_alg`). The terms $v+\sum_iuv^{-(i-1)}$, $u+\sum_jv^j$,
and $u^2v^{-k}+u^{-1}v^{k+1}$ occur once on each side. The terms $u\,Q_F\conj(Q_L)$ and
$v\,Q_L\conj(Q_F)$ do not occur on the left. On the right each occurs twice with opposite signs
and cancels: $u\,Q_F\conj(Q_L)$ between the character of $V'_n\oplus\mathbb C$ and (E), and
$v\,Q_L\conj(Q_F)$ between the character of $V'_n\oplus\mathbb C$ and the free factor of
`SchurTCw`.
The terms $Q_W\conj(Q_W)$ have the coefficient $1$ on the left and $v+u(1-v)=1-\kappa$ on the
right. What is left is
$$ch(T_\lambda)-ch(T_\mu)=\conj(Q_W)+uv\,Q_W
-\kappa\big(Q_\mu\conj(Q_W)+Q_W\conj(Q_\mu)+Q_W\conj(Q_W)\big),$$
which is the difference of the identities
$ch(T_\rho)=\conj(Q_\rho)+uvQ_\rho-\kappa Q_\rho\conj(Q_\rho)$ (`tanChar_eq`) for
$\rho=\lambda$ and $\rho=\mu$, with $Q_\lambda=Q_\mu+Q_W$.

Of the hypotheses of an L-shaped triple the proof uses that $\lambda/\mu$ is a vertical strip
(through `stripHookLp`, which needs only $\mu\subseteq\lambda$) and $|\lambda|=|\mu|+k+2$; it
does not use $n\ge 3$. -/
/-- **The balance of characters** (`CharBalance` of `ZetaClass.lean`): for an L-shaped triple
`T = (μ, (2, 1^k); λ)`, the character of `V_T ⊕ gl_s` is the sum of the characters of the free
factor of `WindowGermTCw`, of `ℂ^{s-1}` (`stairL`), of `V'_n ⊕ ℂ` through `stripHom`, of the free
factor of `SchurTCw`, and of formula (E). -/
theorem charBalance : CharBalance := by
  intro μ lam k n hn hL
  obtain ⟨hs, hsize, -⟩ := hL
  have hsub : μ.cells ⊆ lam.cells := YoungDiagram.cells_subset_iff.2 hs.1
  have hQ : qChar lam.cells = qChar μ.cells + qChar (lam.cells \ μ.cells) := by
    rw [qChar, qChar, qChar, add_comm]
    exact (Finset.sum_sdiff hsub).symm
  have hV : ((vtWts μ (hook21 k) lam).map ex).sum =
      tanChar μ + ((tangentWts (hook21 k)).map ex).sum + tanChar lam := by
    rw [vtWts, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      tangentWts_char μ, tangentWts_char lam]
  rw [hV]
  exact balance_alg (ex (wt2 1 0)) (ex (wt2 0 1)) (tanChar μ) _ (tanChar lam)
    (qChar μ.cells) (conj (qChar μ.cells)) (qChar (lam.cells \ μ.cells))
    (conj (qChar (lam.cells \ μ.cells))) (qChar lam.cells) (conj (qChar lam.cells))
    (qChar (firstBoxes μ lam hn)) (conj (qChar (firstBoxes μ lam hn)))
    (qChar (lastBoxes μ lam hn)) (conj (qChar (lastBoxes μ lam hn)))
    (∑ i ∈ Finset.Icc 1 k, M 1 (-((i : ℤ) - 1))) (∑ j ∈ Finset.Icc 1 k, M 0 1 ^ j)
    (M 2 (-(k : ℤ))) (M (-1) ((k : ℤ) + 1)) _ _ _ _
    (TanChar.tanChar_eq μ) (TanChar.tanChar_eq lam) hQ (by rw [hQ, conj_add])
    (hook21_char k) (gl_char μ lam) (stairL_char k) (Y_char μ lam hn k hs hsize) rfl

end

end Balance

end Zeta

end UnionCorr
