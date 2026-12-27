import StanleyConj.HookRibbonInitialOutgoingBasis

/-!
# From separate incoming column families to equation (5)

Codex, `bdd_circular_facets.md` §4, equations (4)–(6), at 52e4bc7
(unpublished). Use the whole incoming matrix, with a shift of one in the
strict triangle. Only after comparison do we retain the selected columns
and extend by the prescribed kernels.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p : ℕ} {S : Finset (LSite p)} {pos : Bool}
  {J : Bool → Fin p → Fin p} {K M N : LineBlocks p}

/-- Lower unitriangular images of the columns of a partial
permutation with arbitrary combinations of sufficiently late
columns. The physical shift d is zero or one. -/
def incomingFamily (I : Finset (Fin p)) (J : Fin p → Fin p) (d : ℕ) :
    Set (Matrix (Fin p) (Fin p) ℂ) :=
  {A | ∃ g C : Matrix (Fin p) (Fin p) ℂ,
    g.IsLowerTriangular ∧ (∀ r, g r r = 1) ∧
    (∀ j i, C j i ≠ 0 → j ∈ I ∧ i.val + d ≤ j.val) ∧
    ∀ r i, A r i = ∑ j, g r (J j) * C j i}

/-- Extend both incoming blocks simultaneously with the specified
outgoing kernels and restrict to the chosen line. -/
def restoreLine (pos : Bool) (S : Finset (LSite p)) (K M : LineBlocks p) :=
  readLine pos (fun t => restoreCols (markedColumns S t) (K t) (M t))

/-- The selected columns in two independent members of the incoming
families give a point of the simultaneous endpoint family. Divide
each coefficient in (5) by the terminal entry of its kernel vector. -/
theorem restoreLine_mem (pos : Bool)
    (hK : ∀ t, OutgoingBasis (markedColumns S t) (J t) (K t))
    (hm : ∀ t, M t ∈ incomingFamily (markedColumns S (!t))ᶜ (J (!t)) t.toNat) :
    restoreLine pos S K M ∈ endpointFamily pos S := by
  simp only [incomingFamily,Set.mem_ofPred] at hm
  choose g C hg hd hc he using hm
  let H (t : Bool) : KernelTilt p := ⟨K t,g (!t),J t,(hK t).lower,(hK t).diag,
    (hK t).bound,hg (!t),hd (!t)⟩
  let A : LineBlocks p := fun t => Matrix.of fun j i =>
    if i ∈ markedColumns S t then C t j i / K (!t) (J (!t) j) j else 0
  have hs : StackSparse S A := by
    intro t i j hn
    have hi : i ∈ markedColumns S t := by by_contra h; exact hn (by simp [A,h])
    have hne : C t j i ≠ 0 := by intro h; exact hn (by simp [A,h])
    obtain ⟨hj,hij⟩ := hc t j i hne
    exact ⟨(mem_filter.mp hi).2,fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩),hij⟩
  have hval (t : Bool) : retainCols (markedColumns S t) (M t) =
      (H (!t)).lastColumns * A t := by
    ext r i
    rw [retainCols,Matrix.of_apply,Matrix.mul_apply]
    by_cases hi : i ∈ markedColumns S t
    · rw [ite_eq_left hi,he]
      refine sum_congr rfl fun j _ => ?_
      by_cases hn : C t j i = 0
      · simp [A,hn]
      have hne := (hK (!t)).terminal j (mem_compl.mp (hc t j i hn).1)
      simp only [KernelTilt.lastColumns,H,Matrix.of_apply,Bool.not_not,A,ite_eq_left hi,
        mul_assoc,mul_div_cancel₀ _ hne]
    · simp [A,hi]
  refine ⟨H,A,hs,?_⟩
  unfold restoreLine
  apply congrArg (readLine pos)
  funext t
  rw [restoreCols,hval]
  rfl

/-- The extension to the prescribed kernel and subsequent restriction
are linear, so affine specializations may be taken independently. -/
theorem restoreLine_affine (pos : Bool) (S : Finset (LSite p)) (K M N : LineBlocks p)
    (z : ℂ) :
    restoreLine pos S K (M + z • N) =
      fun c => restoreLine pos S K M c + z * restoreLine pos S K N c := by
  funext c
  simp only [restoreLine,readLine,Pi.add_apply,Pi.smul_apply,restoreCols_affine]
  split <;> simp

/-- The preimage of the endpoint closure under restoration is closed
under limits along affine lines. -/
theorem restoreLine_specialize (h : ∀ z : ℂ, z ≠ 0 →
    restoreLine pos S K (M + z • N) ∈ zeroLocus ℂ (vanishingIdeal ℂ (endpointFamily pos S))) :
    restoreLine pos S K M ∈ zeroLocus ℂ (vanishingIdeal ℂ (endpointFamily pos S)) := by
  apply mem_zeroLocus_iff.mpr
  intro f hf
  let W (c : NCoord p) :=
    Polynomial.C (restoreLine pos S K M c) + Polynomial.X * Polynomial.C (restoreLine pos S K N c)
  have hz : aeval W f = 0 := by
    apply punctured_zero
    intro z hn
    rw [← Polynomial.coe_aeval_eq_eval,comp_aeval_apply]
    simp only [W,Polynomial.coe_aeval_eq_eval,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X]
    have he := h z hn
    rw [restoreLine_affine] at he
    exact mem_zeroLocus_iff.mp he f hf
  have he := comp_aeval_apply W (Polynomial.aeval (0 : ℂ)) f
  rw [hz] at he
  simpa [W] using he.symm

end SymFun.HookRibbon.Circular
