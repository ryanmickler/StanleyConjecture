import StanleyConj.JackOrbitHooks

/-!
# Normalization of the symmetric Jack polynomial in the orbit space

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Lemma 2.3, p. 4, Theorem 4.8
and Corollary 4.9, pp. 9–10. The symmetric elements of the limiting space are multiples of
`P_λ`. Counting squarefree fillings of the minimal shape determines the scalar for `J_λ`.
-/

noncomputable section
open scoped Classical
open KnopInterp JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n : ℕ} {P : YoungDiagram → SymFun K} {lam : YoungDiagram}

/-- The increasing rearrangement λ⁻ from Knop–Sahi, Theorem 4.8. -/
def increasing (n : ℕ) (lam : YoungDiagram) : Fin n → ℕ := ydFun n lam ∘ Fin.revPerm

/-- Reversing the partition gives the minimal member of its orbit. -/
theorem increasing_mono (n : ℕ) (lam : YoungDiagram) : Monotone (increasing n lam) :=
  fun _ _ h => antitone_ydFun n lam (Fin.rev_le_rev.mpr h)

/-- The increasing shape lies in the partition's orbit. -/
theorem increasing_orbit (n : ℕ) (lam : YoungDiagram) :
    InOrbit (ydFun n lam) (increasing n lam) := ⟨Fin.revPerm,rfl⟩

/-- For a Jack family and `|λ| = n + 1`, the coefficient of `P_λ` in `n + 1` variables is one
at every permutation of the padded row lengths. -/
private theorem coeff_P_orbit (hP : IsJackP jackAlpha P) (hl : lam.size = n)
    (i : ↥(orbitFin (ydFun n lam))) : coeff (mono i.val) (toPoly n (P lam)) = 1 := by
  rw [coeff_orbit _ (mem_orbitFin.mp i.prop)]
  have h := hP.monic lam
  rw [hl] at h
  exact h

/-- In `d = |λ| > 0` variables, if an orbital coefficient function for `λ` takes the value `c`
on the entire orbit, then all its degree-`d` coefficients agree with those of `c P_λ`. This
proves the invariant-line conclusion of Knop–Sahi Lemma 2.3, p. 4, for our limiting space. -/
theorem orbital_symmetric (hP : IsJackP jackAlpha P) (hl : lam.size = n+1)
    {f : (Fin (n+1) → ℕ) → K} (hf : Orbital (ydFun (n+1) lam) f) {c : K}
    (hc : ∀ i : ↥(orbitFin (ydFun (n+1) lam)), f i.val = c)
    {b : Fin (n+1) → ℕ} (hb : size b = n+1) :
    f b = coeff (mono b) (toPoly (n+1) (P lam)) * c := by
  have he : size b = size (ydFun (n+1) lam) :=
    hb.trans (hl.symm.trans (size_ydFun (lam.length_le_size.trans hl.le)).symm)
  obtain ⟨p,h⟩ := orbit_expansion (increasing_mono _ _) (increasing_orbit (n+1) lam)
  have hu := h _ (orbital_jackP hP hl) _ he
  simp only [coeff_P_orbit hP hl, mul_one] at hu
  apply mul_right_cancel₀ (hookProduct_ne_zero (increasing (n+1) lam))
  rw [h _ hf _ he, mul_right_comm _ c, hu, sum_mul]
  exact sum_congr rfl fun i _ => by rw [hc]

/-- For `|λ| = d > 0`, the squarefree coefficient of `P_λ` in `d` variables times the full
hook product of `λ⁻` equals the orbit size times the squarefree coefficient of `F_{λ⁻}`. This
is the squarefree comparison in Knop–Sahi Theorem 4.8, pp. 9–10. -/
private theorem squarefree_jackP_mul_hookProduct (hP : IsJackP jackAlpha P) (hl : lam.size = n+1) :
    coeff (mono 1) (toPoly (n+1) (P lam)) * hookProduct (increasing (n+1) lam) =
      (orbitFin (increasing (n+1) lam)).card *
        coeff (mono 1) (nonsymF (increasing (n+1) lam)) := by
  obtain ⟨p,h⟩ := orbit_expansion (increasing_mono _ _) (increasing_orbit (n+1) lam)
  have he : size (1 : Fin (n+1) → ℕ) = size (ydFun (n+1) lam) := by
    rw [size_ydFun (lam.length_le_size.trans hl.le),hl]
    simp [size]
  have ho : orbitFin (increasing (n+1) lam) = orbitFin (ydFun (n+1) lam) := by
    ext b
    rw [mem_orbitFin,mem_orbitFin]
    exact ⟨(increasing_orbit _ _).trans,(increasing_orbit _ _).symm.trans⟩
  have h1 (i : ↥(orbitFin (ydFun (n+1) lam))) : (1 : Fin (n+1) → ℕ) ∘ p i = 1 := rfl
  have hu := h _ (orbital_jackP hP hl) _ he
  simp only [h1,coeff_P_orbit hP hl,mul_one,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hu
  rw [ho]
  exact hu

/-- For `|λ| = d > 0`, multiplying the squarefree coefficient of `P_λ` by the lower hook
product gives `d!`. The hook comparison cancels the stabilizer in the orbit count. -/
theorem squarefree_jackJ_of_pos (hP : IsJackP jackAlpha P) (hl : lam.size = n+1) :
    jackC jackAlpha lam * coeff (mono 1) (toPoly (n+1) (P lam)) = (n+1).factorial := by
  let a := increasing (n+1) lam
  have ha : Monotone a := increasing_mono _ _
  have ho : InOrbit (ydFun (n+1) lam) a := increasing_orbit _ _
  have hs : sortC a = ydFun (n+1) lam :=
    (sortC_eq_of_inOrbit ho).trans (sortC_of_antitone (antitone_ydFun _ _))
  have hlen := lam.length_le_size.trans hl.le
  have hd := (size_eq_of_inOrbit ho).trans ((size_ydFun hlen).trans hl)
  have hh := hook_comparison ha hlen hs
  have hf := squarefree_minimal ha hd
  have hm := squarefree_jackP_mul_hookProduct hP hl
  have hc : ((orbitFin a).card : K) * ((∏ i, multiplicityBelow a i : ℕ) : K) =
      ((n+1).factorial : K) := by rw [← Nat.cast_mul,orbit_count]
  have hn : restHooks a ≠ 0 := prod_ne_zero_iff.mpr fun s _ => by
    split_ifs
    · exact one_ne_zero
    · exact hook_ne_zero _ _ _
  apply mul_right_cancel₀ (mul_ne_zero (hookProduct_ne_zero a) hn)
  rw [← mul_assoc, mul_assoc (jackC _ _), hm]
  change jackC jackAlpha lam * ((orbitFin a).card * coeff (mono 1) (nonsymF a)) * _ = _
  calc
    _ = (orbitFin a).card * (jackC jackAlpha lam *
        (coeff (mono 1) (nonsymF a) * restHooks a)) := by ring
    _ = _ := by rw [hf,← mul_assoc (jackC _ _),hh,← hc]; ring

/-- For every Jack family and every partition `λ` of size `d`, the coefficient of `m_{(1^d)}`
in `J_λ` is `d!`, including when `d = 0`.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Corollary 4.9, p. 10, gives
this coefficient in at least `d` variables. We compute it in `d` variables to fix the
normalization of the symmetric tableau sum. -/
theorem knop_sahi1996_cor_4_9_squarefree (hP : IsJackP jackAlpha P) (lam : YoungDiagram) :
    monCoeff lam.size (YoungDiagram.rect 1 lam.size) (jackJ jackAlpha P lam) =
      lam.size.factorial := by
  cases hl : lam.size with
  | zero =>
    have hz : lam.cells = ∅ := card_eq_zero.mp hl
    have he : YoungDiagram.rect 1 0 = lam := by
      have hr : (YoungDiagram.rect 1 0).cells = ∅ :=
        card_eq_zero.mp (show (YoungDiagram.rect 1 0).size = 0 by simp [PairForm.size_rect])
      ext c
      simp [hz,hr]
    have hm := hP.monic lam
    rw [hl] at hm
    rw [he,jackJ,monCoeff_smul,hm,jackC,hz]
    simp
  | succ n =>
    have he : expVec (YoungDiagram.rect 1 (n+1)) (n+1) = mono 1 := by
      ext i
      simp [expVec,YoungDiagram.rowLen_rect]
      omega
    rw [jackJ,monCoeff_smul,monCoeff,he]
    exact squarefree_jackJ_of_pos hP hl

end SymFun.KnopSahi
