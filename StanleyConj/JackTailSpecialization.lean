import StanleyConj.JackCompositionTableau

/-!
# Specialization from nonsymmetric to symmetric Jack polynomials

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 4.10, p. 11, sets an
initial block of variables to zero. In Lean, `JackCompositionTableau` already carries out the
orbit-space and normalization argument for the ordinary tableau sum. We combine its symmetric
formula with the restriction of labels to deduce the specialization for any embedding into the
final block.
-/

noncomputable section
open scoped Classical
open KnopInterp JackLimit MvPolynomial
namespace SymFun.KnopSahi
variable {n m N : ℕ} {lam : YoungDiagram} {P : YoungDiagram → SymFun K}

/-- For a Jack family, let `a` rearrange the rows of `λ` padded to `n` parts and extend `a` by
zeros to `N + 1` parts. Embed `m` variables among indices `≥ n`. If `c` agrees with `b` on the
image and is zero elsewhere, the coefficient at `c` in the padded `F` equals that at `b` in
`J_λ`.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 4.10, p. 11, retains
the whole final block and assumes its size is at least the last occupied row index in the
paper's one-based numbering. The coefficient form here allows any subset of the final
variables, in any order. -/
theorem knop_sahi1996_thm_4_10_specialization (hP : IsJackP jackAlpha P)
    {a : Fin n → ℕ} (hlen : lam.length ≤ n) (ho : InOrbit (ydFun n lam) a)
    (h : n ≤ N+1) (e : Fin m ↪ Fin (N+1)) (hi : ∀ i, n ≤ (e i).val)
    {b : Fin m → ℕ} {c : Fin (N+1) → ℕ} (he : ∀ i, c (e i) = b i)
    (hz : ∀ i, i ∉ Set.range e → c i = 0) :
    coeff (mono b) (toPoly m (jackJ jackAlpha P lam)) =
      coeff (mono c) (nonsymF (padTo (N+1) a)) := by
  rw [knop_sahi1996_thm_5_1_symmetric hP hlen ho]
  exact coeff_ordinarySum_eq_coeff_nonsymF h a e hi he hz

/-- Every Jack family satisfies `TailSpecialization`. For a partition of size `d` we use
`2d + 1` variables, setting the first `d + 1` to zero. Both blocks have at least `ℓ(λ)`
variables, so this gives the coefficient case of Knop–Sahi Theorem 4.10, p. 11, needed for
partition tableaux. -/
theorem knop_sahi1996_thm_4_10_tail_specialization (hP : IsJackP jackAlpha P) :
    TailSpecialization P := by
  intro lam μ _
  let d := lam.size
  let e : Fin d ↪ Fin (2*d+1) :=
    ⟨fun i => ⟨d+1+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let c := fun i : Fin (2*d+1) => if i.val < d+1 then 0 else μ.rowLen (i.val - (d+1))
  have hlen : lam.length ≤ d := lam.length_le_size
  have hv (i : Fin d) : (e i).val = d+1+i.val := rfl
  have he (i : Fin d) : c (e i) = ydFun d μ i := by
    unfold c
    rw [hv, if_neg (by omega),Nat.add_sub_cancel_left]
    rfl
  have hz (i : Fin (2*d+1)) (hi : i ∉ Set.range e) : c i = 0 := by
    unfold c
    apply if_pos
    by_contra h
    exact hi ⟨⟨i.val-(d+1),by omega⟩,Fin.ext (show d+1+(i.val-(d+1)) = i.val by omega)⟩
  have ha : padTo (2*d+1) (ydFun d lam) = padded lam := by
    funext i
    unfold padTo
    split_ifs with h
    · rfl
    · exact (YoungDiagram.rowLen_eq_zero_of_length_le (hlen.trans (le_of_not_gt h))).symm
  have h := knop_sahi1996_thm_4_10_specialization hP hlen
    (a := ydFun d lam) ⟨1,rfl⟩ (by omega) e (fun i => by rw [hv]; omega) he hz
  rw [ha] at h
  exact h

end SymFun.KnopSahi
