import StanleyConj.JackNonsymmetric
import StanleyConj.JackTableauSupport

/-!
# Tableau coefficients on the final variables

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorems 4.10 and 5.1, pp. 11
and 13. In degree `d` we use `2d + 1` variables and set the first `d + 1` to zero. The last
`d` variables suffice to recover every monomial coefficient. This file proves the
combinatorial identity for `nonsymF`. The comparison with `J` is conditional on
`TailSpecialization P` here and is proved in `JackTailSpecialization`.
-/

noncomputable section
open scoped Classical
open KnopInterp YoungDiagram Finset MvPolynomial
namespace SymFun.KnopSahi
local notation "K" => RatFunc ℚ

/-- The composition consisting of the rows of λ followed by zeros in the
alphabet used for the degree-d specialization of Theorem 4.10. -/
abbrev padded (lam : YoungDiagram) := ydFun (2 * lam.size + 1) lam

/-- The exponent vector of a monomial of content μ in the final d variables.
The first d+1 exponents are zero. -/
def tailExp (d : ℕ) (μ : YoungDiagram) : Fin (2*d+1) →₀ ℕ :=
  mono fun i => if i.val < d+1 then 0 else μ.rowLen (i.val - (d+1))

variable {lam μ : YoungDiagram}

/-- Every occupied row belongs to the initial block of the alphabet. -/
theorem in_prefix (s : Box (padded lam)) : s.1.val < lam.size + 1 := by
  have hs : s.1.val < lam.length :=
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.zero_lt_of_lt s.2.isLt))
  exact Nat.lt_succ_of_lt (hs.trans_le lam.length_le_size)

/-- The diagram of a padded partition is the original Young diagram. -/
def unpad (lam : YoungDiagram) : Box (padded lam) ≃ ↥lam.cells where
  toFun s := ⟨(s.1.val, s.2.val), mem_iff_lt_rowLen.mpr s.2.isLt⟩
  invFun s := ⟨⟨s.val.1, by
    have hi : s.val.1 < lam.length :=
      mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le _) s.prop)
    have := lam.length_le_size
    omega⟩, ⟨s.val.2, mem_iff_lt_rowLen.mp s.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The upper part of the twisted leg vanishes for a partition. The
remaining rows counted in §4 are exactly the cells below the given box. -/
private theorem leg_padded (s : Box (padded lam)) :
    ∑ k, legTerm (padded lam) s.1 s.2.val k = lam.leg (unpad lam s).val := by
  let N := 2 * lam.size + 1
  let j := s.2.val
  have hcol : lam.colLen j ≤ N := (lam.colLen_anti 0 j (Nat.zero_le _)).trans
    (lam.length_le_size.trans (by unfold N; omega))
  let S := univ.filter fun k : Fin N => s.1.val < k.val ∧ k.val < lam.colLen j
  have hterm (k : Fin N) : legTerm (padded lam) s.1 j k =
      if s.1.val < k.val ∧ k.val < lam.colLen j then 1 else 0 := by
    have hm : k.val < lam.colLen j ↔ j < padded lam k :=
      mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
    have ha := antitone_ydFun N lam
    unfold legTerm
    have h1 : k < s.1 → padded lam s.1 ≤ padded lam k := fun h => ha h.le
    have h2 : s.1 < k → padded lam k ≤ padded lam s.1 := fun h => ha h.le
    simp only [hm]
    split_ifs <;> omega
  change ∑ k, legTerm (padded lam) s.1 j k = lam.colLen j - s.1.val - 1
  rw [sum_congr rfl fun k _ => hterm k, sum_boole]
  have hcard : S.card = (Ico (s.1.val+1) (lam.colLen j)).card := by
    apply card_bij (fun k _ => k.val)
    · exact fun k hk => mem_Ico.mpr (mem_filter.mp hk).2
    · exact fun _ _ _ _ => Fin.ext
    · intro k hk
      have hh := mem_Ico.mp hk
      exact ⟨⟨k, hh.2.trans_le hcol⟩, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  change S.card = _
  rw [hcard, Nat.card_Ico]
  omega

/-- On a partition, a twisted hook evaluates the critical-cell factor
of the symmetric tableau formula. -/
private theorem hook_padded (s : Box (padded lam)) :
    hook (padded lam) s.1 s.2.val = Polynomial.aeval jackAlpha
      (Polynomial.C (lam.arm (unpad lam s).val + 1) * Polynomial.X +
        Polynomial.C (lam.leg (unpad lam s).val + 1) : Polynomial ℕ) := by
  have ha : lam.arm (unpad lam s).val + 1 = padded lam s.1 - s.2.val := by
    change padded lam s.1 - s.2.val - 1 + 1 = _
    have := s.2.isLt
    omega
  rw [hook, leg_padded, ha]
  simp [add_assoc]

/-- For `|μ| = d`, send label `i` to `d + 1 + i` in the final block of `d` variables. -/
private def tailLabel {d : ℕ} (h : μ.size = d) : Fin μ.rowLens.length ↪ Fin (2*d+1) where
  toFun i := ⟨d + 1 + i.val, by
    have hi : i.val < μ.colLen 0 := i.isLt.trans_eq YoungDiagram.length_rowLens
    have hh : μ.colLen 0 ≤ d := μ.length_le_size.trans h.le
    omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Transport a filling of `λ` with labels indexed by the parts of `μ` to the padded diagram,
using `tailLabel` when `|μ| = |λ|`. -/
private def liftLabels (h : μ.size = lam.size) (T : Filling lam μ) :
    Box (padded lam) → Fin (2*lam.size+1) :=
  tailLabel h ∘ T ∘ unpad lam

/-- When `|μ| = |λ|`, each lifted label strictly exceeds its cell's row index. Thus the first
column satisfies the basement restriction and has no 0-critical cells. -/
private theorem lift_gt (h : μ.size = lam.size) (T : Filling lam μ) (s : Box (padded lam)) :
    s.1 < liftLabels h T s :=
  (in_prefix s).trans_le (Nat.le_add_right _ _)

/-- The attack conditions on a partition are equivalent to those on its
padded composition under the relabeling, in both directions. -/
private theorem proper_lift (h : μ.size = lam.size) (T : Filling lam μ) :
    Proper (liftLabels h T) ↔ Admissible T := by
  have he (s t : Box (padded lam)) : liftLabels h T s = liftLabels h T t ↔
      T (unpad lam s) = T (unpad lam t) := (tailLabel h).injective.eq_iff
  constructor
  · intro hp s t
    obtain ⟨s,rfl⟩ := (unpad lam).surjective s
    obtain ⟨t,rfl⟩ := (unpad lam).surjective t
    intro hat hst
    exact hp s t (by
      simp only [unpad, Equiv.coe_fn_mk] at hat
      unfold Attacks
      omega) ((he s t).mpr hst)
  · intro ha s t hat hst
    have hst' := (he s t).mp hst
    have h1 := mt (ha (unpad lam s) (unpad lam t)) (not_not.mpr hst')
    have h2 := mt (ha (unpad lam t) (unpad lam s)) (not_not.mpr hst'.symm)
    simp only [unpad, Equiv.coe_fn_mk] at h1 h2
    unfold Attacks at hat
    omega

/-- Using only the final variables makes the 0-critical cells of a lifted filling exactly its
ordinary critical cells. -/
private theorem critical_lift (h : μ.size = lam.size) (T : Filling lam μ) (s : Box (padded lam)) :
    liftLabels h T s = leftLabel (liftLabels h T) s ↔ Critical T (unpad lam s) := by
  unfold leftLabel Critical
  split_ifs with hj
  · rw [iff_of_false (lift_gt h T s).ne']
    rintro ⟨t,_,hc,_⟩
    change t.val.2 + 1 = s.2.val at hc
    omega
  · let t : Box (padded lam) := ⟨s.1, ⟨s.2.val - 1, by omega⟩⟩
    change (tailLabel h) (T (unpad lam s)) = (tailLabel h) (T (unpad lam t)) ↔ _
    rw [(tailLabel h).injective.eq_iff]
    constructor
    · intro he
      exact ⟨unpad lam t, rfl, show s.2.val - 1 + 1 = s.2.val by omega, he.symm⟩
    · rintro ⟨u, hr, hc, he⟩
      have hu : u = unpad lam t := by
        apply Subtype.ext
        apply Prod.ext
        · exact hr
        change u.val.2 + 1 = s.2.val at hc
        change u.val.2 = s.2.val - 1
        omega
      rwa [hu, eq_comm] at he

/-- For `|μ| = |λ|`, the nonsymmetric weight of a lifted admissible filling is the evaluation
of its ordinary weight polynomial at the Jack parameter. -/
private theorem coeff0_lift (h : μ.size = lam.size) (T : Filling lam μ) (ha : Admissible T) :
    coeff0 (liftLabels h T) = Polynomial.aeval jackAlpha (weight T) := by
  rw [coeff0, if_pos ((proper_lift h T).mpr ha), weight, map_prod, prod_filter,
    ← Equiv.prod_comp (unpad lam)]
  refine prod_congr rfl fun s _ => ?_
  simp only [factor, (lift_gt h T s).not_gt, and_false, if_false, critical_lift, hook_padded]

/-- The exponent vector of the content monomial `∏ s, X (T s)` of a filling `T`. -/
def content {n : ℕ} {a : Fin n → ℕ} (T : Box a → Fin n) : Fin n →₀ ℕ :=
  ∑ s, Finsupp.single (T s) 1

/-- Each exponent counts the cells with the specified label. -/
theorem content_apply {n : ℕ} {a : Fin n → ℕ} (T : Box a → Fin n) (i : Fin n) :
    content T i = (univ.filter fun s => T s = i).card := by
  simp [content, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

/-- Every index at which `tailExp` is nonzero is the image under `tailLabel` of a positive
part of `μ`. -/
private theorem tailLabel_range (h : μ.size = lam.size) (i : Fin (2*lam.size+1))
    (hi : tailExp lam.size μ i ≠ 0) : ∃ j, tailLabel h j = i := by
  simp only [tailExp, mono_apply] at hi
  split_ifs at hi with he
  · exact (hi rfl).elim
  · have hj : i.val - (lam.size+1) < μ.colLen 0 :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hi))
    refine ⟨⟨_, hj.trans_eq YoungDiagram.length_rowLens.symm⟩, Fin.ext ?_⟩
    exact Nat.add_sub_of_le (Nat.le_of_not_gt he)

/-- If `|μ| = d`, the exponent of `tailExp d μ` at `tailLabel h i` is part `i` of `μ`. -/
private theorem tailExp_label (h : μ.size = lam.size) (i : Fin μ.rowLens.length) :
    tailExp lam.size μ (tailLabel h i) = μ.rowLens.get i := by
  simp only [tailExp, mono_apply, show (tailLabel h i).val = lam.size + 1 + i.val from rfl,
    List.get_eq_getElem, get_rowLens]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- The nonsymmetric content condition on a lifted labeling is equivalent
to the original multiplicity conditions. -/
private theorem content_lift (h : μ.size = lam.size) (T : Filling lam μ) :
    content (liftLabels h T) = tailExp lam.size μ ↔ HasContent T := by
  have he (i : Fin μ.rowLens.length) :
      content (liftLabels h T) (tailLabel h i) = (univ.filter fun s => T s = i).card := by
    rw [content_apply]
    apply card_bij (fun s _ => unpad lam s)
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _, (tailLabel h).injective (mem_filter.mp hs).2⟩
    · exact fun _ _ _ _ he => (unpad lam).injective he
    · intro s hs
      obtain ⟨s, rfl⟩ := (unpad lam).surjective s
      exact ⟨s, mem_filter.mpr ⟨mem_univ _, congrArg (tailLabel h) (mem_filter.mp hs).2⟩, rfl⟩
  constructor
  · intro hc i
    rw [← he, hc, tailExp_label]
  · intro ht
    ext j
    by_cases hj : ∃ i, tailLabel h i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [he, ht, tailExp_label]
    · rw [not_ne_iff.mp (mt (tailLabel_range h j) hj), content_apply, card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun s hs =>
        hj ⟨T (unpad lam s), (mem_filter.mp hs).2⟩

/-- If `|μ| = |λ|`, every proper filling of the padded diagram with content `tailExp |λ| μ`
comes from an admissible tableau of shape `λ` and content `μ`. -/
private theorem exists_lift (h : μ.size = lam.size)
    (U : Box (padded lam) → Fin (2*lam.size+1)) (hc : content U = tailExp lam.size μ)
    (hp : Proper U) : ∃ T : Tableau lam μ, liftLabels h T.val = U := by
  have hj (s : Box (padded lam)) : ∃ j, tailLabel h j = U s := by
    apply tailLabel_range h
    rw [← hc, content_apply]
    exact card_ne_zero.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  choose V hV using hj
  let T : Filling lam μ := V ∘ (unpad lam).symm
  have he : liftLabels h T = U := by
    funext s
    simp only [liftLabels, T, Function.comp_apply, Equiv.symm_apply_apply, hV]
  exact ⟨⟨T, (proper_lift h T).mp (he.symm ▸ hp),
    (content_lift h T).mp (by rw [he, hc])⟩, he⟩

/-- For `|μ| = |λ| = d`, the coefficient of `tailExp d μ` in `F` of the padded partition is
the sum of the weights of admissible tableaux of shape `λ` and content `μ`. This implements
the restriction of labels in the proof of Knop–Sahi Theorem 5.1, p. 13. -/
theorem nonsymF_tail_coeff (h : μ.size = lam.size) :
    coeff (tailExp lam.size μ) (nonsymF (padded lam)) =
      Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) := by
  rw [knop_sahi1996_thm_5_1_nonsymmetric, tableauF, coeff_sum, map_sum]
  have hi : Function.Injective (fun T : Tableau lam μ => liftLabels h T.val) := by
    intro T U he
    apply Subtype.ext
    funext s
    obtain ⟨s,rfl⟩ := (unpad lam).surjective s
    exact (tailLabel h).injective (congrFun he s)
  have hterm (U : Box (padded lam) → Fin (2*lam.size+1)) :
      C (coeff0 U) * ∏ s, X (U s) = monomial (content U) (coeff0 U) := by
    rw [content, monomial_sum_index]; rfl
  symm
  apply Fintype.sum_of_injective _ hi
  · intro U hu
    rw [hterm, coeff_monomial]
    split_ifs with he
    · by_contra hn
      exact hu (exists_lift h U he ((coeff0_ne_iff U).mp hn).1)
    · rfl
  · intro T
    rw [hterm, (content_lift h T.val).mpr T.prop.2, coeff_monomial, if_pos rfl, coeff0_lift h _ T.prop.1]

/-- Coefficient form of Knop–Sahi Theorem 4.10, p. 11, for partitions in degree `d`. The
coefficient of `m_μ` in `J_λ` must equal the coefficient in `F` of the padded `λ` with content
`μ` on the last `d` variables. Taking `n = 2d + 1` and `m = d + 1` ensures
`ℓ(λ) ≤ min(m, n - m)`. -/
def TailSpecialization (P : YoungDiagram → SymFun K) : Prop :=
  ∀ lam μ : YoungDiagram, μ.size = lam.size →
    monCoeff lam.size μ (jackJ jackAlpha P lam) =
      coeff (tailExp lam.size μ) (nonsymF (padded lam))

/-- Assuming `TailSpecialization P`, the coefficient of `m_μ` in `J_λ` for `|μ| = |λ|` is the
sum of the admissible tableau weights. This is the coefficient deduction in the proof of
Knop–Sahi Theorem 5.1, p. 13. -/
theorem tableau_coeff_of_tailSpecialization {P : YoungDiagram → SymFun K}
    (h : TailSpecialization P) (lam μ : YoungDiagram) (hs : μ.size = lam.size) :
    monCoeff lam.size μ (jackJ jackAlpha P lam) =
      Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) :=
  (h lam μ hs).trans (nonsymF_tail_coeff hs)

end SymFun.KnopSahi
