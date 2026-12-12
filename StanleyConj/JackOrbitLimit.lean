import StanleyConj.JackNonsymmetric
import StanleyConj.JackLimitMain
import StanleyConj.KnopIntegrality

/-!
# Interpolation lifts for the two nonsymmetric Jack recursions

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 4.10, p. 11, compares
symmetric and nonsymmetric polynomials in one orbit space. To realize that argument for the
library's Jack family, we lift the two recursions to interpolation polynomials and take the
Jack limit in top degree.

We use the interpolation conditions, creation operator and Hecke action of F. Knop, *Symmetric
and Non-Symmetric Quantum Capelli Polynomials*,
[arXiv:q-alg/9603028v1](https://arxiv.org/abs/q-alg/9603028v1), Theorem 2.4(a), Corollary 2.5
and Lemma 3.1, pp. 4–5.
-/

noncomputable section
open scoped Classical
open KnopInterp KnopTopPart JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n : ℕ}

/-- Rational functions of `q,t` whose expansion at `q = 1 + αε`, `t = 1 + ε` has no negative
powers of `ε`. -/
def jackRegular : Subring QQt := intSubring.comap ι

/-- Take the constant term of a regular expansion to obtain a coefficient in `ℚ(α)`. -/
def atJack : jackRegular →+* K where
  toFun c := res (ι c.val)
  map_one' := by simp [isInt_one_res.2]
  map_zero' := by simp [isInt_zero_res.2]
  map_add' a b := by simp [res_add]
  map_mul' a b := by
    change res (ι (a.val * b.val)) = _
    rw [map_mul]
    exact res_mul (isInt_iff_mem.mpr a.prop) (isInt_iff_mem.mpr b.prop)

/-- `Reduces g f` means every coefficient of `g` is regular under the Jack substitution and
has residue equal to the corresponding coefficient of `f`. -/
def Reduces {σ : Type} (g : MvPolynomial σ QQt) (f : MvPolynomial σ K) : Prop :=
  ∃ p : MvPolynomial σ jackRegular, MvPolynomial.map jackRegular.subtype p = g ∧
    MvPolynomial.map atJack p = f

/-- The constant polynomial one specializes to one. -/
theorem Reduces.one {σ : Type} : Reduces (1 : MvPolynomial σ QQt) 1 :=
  ⟨1, map_one _, map_one _⟩

/-- Reduction commutes with addition of polynomials. -/
theorem Reduces.add {σ : Type} {g h : MvPolynomial σ QQt} {f k : MvPolynomial σ K}
    (hg : Reduces g f) (hh : Reduces h k) : Reduces (g + h) (f + k) := by
  obtain ⟨p,rfl,rfl⟩ := hg
  obtain ⟨q,rfl,rfl⟩ := hh
  exact ⟨p+q, map_add _ _ _, map_add _ _ _⟩

/-- Reduction commutes with multiplication by a regular scalar. -/
theorem Reduces.smul {σ : Type} {g : MvPolynomial σ QQt} {f : MvPolynomial σ K}
    (hg : Reduces g f) {x : QQt} {y : K} (h : IsInt (ι x) ∧ res (ι x) = y) :
    Reduces (x • g) (y • f) := by
  obtain ⟨p,rfl,rfl⟩ := hg
  let c : jackRegular := ⟨x,isInt_iff_mem.mp h.1⟩
  have hc : atJack c = y := h.2
  refine ⟨C c * p, ?_, ?_⟩ <;> rw [map_mul, map_C, smul_eq_C_mul]
  · rfl
  · rw [hc]

/-- If `g` reduces to `f`, Knop's `heckeBar` applied to `g` reduces to the adjacent variable
swap of `f`. The divided difference is polynomial over the regular subring, so its multiple by
`t - 1` vanishes in the limit. -/
theorem Reduces.heckeBar_swap {g : MvPolynomial (Fin (n+1)) QQt} {f : MvPolynomial (Fin (n+1)) K}
    (hg : Reduces g f) (i : Fin n) :
    Reduces (heckeBar macT i g) (rename (stepSwap i) f) := by
  obtain ⟨p,rfl,rfl⟩ := hg
  obtain ⟨r,hr⟩ := KnopIntegrality.X_sub_X_dvd_sub_rename_swap' i.castSucc i.succ p
  let t : jackRegular := ⟨macT,isInt_iff_mem.mp isInt_ι_macT⟩
  have ht : atJack t = 1 := res_ι_macT
  refine ⟨rename (stepSwap i) p - C (1-t) * (X i.succ * r), ?_, ?_⟩
  · rw [heckeBar_apply, ddiff_eq (r := MvPolynomial.map jackRegular.subtype r) ?_]
    · simp only [map_sub, map_rename, map_mul, map_C, map_one, map_X, smul_eq_C_mul]
      rfl
    · rw [sw, ← map_rename, ← map_sub, hr, map_mul, map_sub, map_X, map_X]
  · simp [map_rename, ht]

/-- Changing coefficients commutes with substitution of polynomials for variables. -/
theorem map_substitute {R S σ τ : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (v : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.map h (aeval v p) = aeval (fun i => MvPolynomial.map h (v i))
      (MvPolynomial.map h p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ u v => rw [map_add, map_add, map_add, map_add, u, v]
  | mul_X _ _ u => simp only [map_mul, map_X, aeval_X, u]

/-- For `g` of degree at most `d` whose degree-`d` component reduces to `f`, the degree-`d+1`
component of Knop's creation operator on `g` reduces to `raise f`. The constant term of the
new linear factor cannot contribute in this degree. -/
theorem Reduces.phi_top {g : MvPolynomial (Fin (n+1)) QQt} {f : MvPolynomial (Fin (n+1)) K}
    {d : ℕ} (hg : Reduces (homogeneousComponent d g) f) (hd : g.totalDegree ≤ d) :
    Reduces (homogeneousComponent (d+1) (phi macQ macT n g)) (raise f) := by
  have ht : (C (cst macT n) * delta macQ n g).totalDegree < d+1 := by
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C, zero_add]
    exact Nat.lt_succ_of_le ((totalDegree_delta_le _ _).trans hd)
  rw [phi_apply, sub_mul, map_sub, homogeneousComponent_eq_zero _ _ ht, sub_zero,
    KnopIntegrality.homogeneousComponent_X_mul]
  have hc := homogeneousComponent_map_of_isHomogeneous (delta macQ n).toLinearMap
      (fun _ _ h => isHomogeneous_delta _ h) d g
  simp only [AlgHom.toLinearMap_apply] at hc
  obtain ⟨p,hp,rfl⟩ := hg
  rw [hc, ← hp]
  have hq := isInt_ι_macQ.inv (by rw [res_ι_macQ]; exact one_ne_zero)
  rw [← map_inv₀, res_ι_macQ, inv_one] at hq
  let q : jackRegular := ⟨macQ⁻¹,isInt_iff_mem.mp hq.1⟩
  have he : atJack q = 1 := hq.2
  let v : Fin (n+1) → MvPolynomial (Fin (n+1)) jackRegular :=
    Fin.cons (C q * X (Fin.last n)) fun i => X i.castSucc
  refine ⟨X (Fin.last n) * aeval v p, ?_, ?_⟩
  · rw [map_mul, map_X, map_substitute, delta]
    congr 3
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [v, q]
  · rw [map_mul, map_X, map_substitute, raise, rename_eq_aeval]
    congr 3
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have hz : (finRotate (n+1)).symm 0 = Fin.last n :=
        (finRotate (n+1)).symm_apply_eq.mpr (by simp)
      simp [v, he, hz]
    · have hs : (finRotate (n+1)).symm i.succ = i.castSucc :=
        (finRotate (n+1)).symm_apply_eq.mpr (by simp)
      simp [v, hs]

/-- For each row, the first-column hook is the residue of a regular geometric quotient. For an
occupied row this realizes the hook in Knop–Sahi Lemma 4.5, p. 8. -/
private theorem hook_lift (a : Fin n → ℕ) (i : Fin n) :
    ∃ x : QQt, IsInt (ι x) ∧ res (ι x) = hook a i 0 := by
  have h := iota_one_sub_div (a i) ((∑ k, legTerm a i 0 k)+1) 0 1 (by simp)
  refine ⟨_, h.1, ?_⟩
  rw [h.2]
  simp [hook, add_assoc]

/-- At an adjacent empty and positive pair, the rank difference is precisely
the twisted leg of the positive row's first cell. -/
private theorem rank_leg {b : Fin (n+1) → ℕ} {i : Fin n}
    (h : b i.castSucc = 0) (h' : 0 < b i.succ) :
    kIdx b i.castSucc = kIdx b i.succ + ∑ k, legTerm b i.succ 0 k := by
  rw [kIdx, kIdx, ← sum_add_distrib,
    ← Equiv.sum_comp (stepSwap i) (fun j => if (j < i.castSucc ∧ b i.castSucc ≤ b j) ∨ (i.castSucc < j ∧ b i.castSucc < b j) then (1 : ℕ) else 0)]
  apply sum_congr rfl
  intro j _
  unfold legTerm
  by_cases he : j = i.castSucc
  · subst j
    simp [stepSwap, h, h', h'.ne']
  by_cases he' : j = i.succ
  · subst j
    simp [stepSwap, h, h']
  rw [stepSwap, Equiv.swap_apply_of_ne_of_ne he he']
  have hv : i.succ.val = i.castSucc.val + 1 := rfl
  split_ifs <;> omega

/-- At an empty row followed by a positive row of first hook `d`, there are regular scalars
with residues `d - 1` and `1` whose combination cancels the old interpolation value. This
lifts the coefficients of the tableau swap to `ℚ(q,t)`. -/
private theorem ratio_lift {b : Fin (n+1) → ℕ} {i : Fin n}
    (h : b i.castSucc = 0) (h' : 0 < b i.succ) :
    ∃ u w : QQt, (IsInt (ι u) ∧ res (ι u) = hook b i.succ 0 - 1) ∧
      (IsInt (ι w) ∧ res (ι w) = 1) ∧
      u * ((macT - 1) * bar macQ macT b i.succ) +
        w * (bar macQ macT b i.castSucc - bar macQ macT b i.succ) = 0 := by
  let k := ∑ j, legTerm b i.succ 0 j
  let w := macQ ^ b i.succ * macT ^ k
  have hw : IsInt (ι w) ∧ res (ι w) = 1 := by
    rw [show ι w = _ from (map_mul ι _ _), map_pow, map_pow]
    exact ⟨(isInt_ι_macQ.pow _).mul (isInt_ι_macT.pow _), by
      rw [res_mul (isInt_ι_macQ.pow _) (isInt_ι_macT.pow _), res_pow isInt_ι_macQ,
        res_pow isInt_ι_macT, res_ι_macQ, res_ι_macT, one_pow, one_pow, one_mul]⟩
  have hr : w * bar macQ macT b i.castSucc = bar macQ macT b i.succ := by
    unfold bar w
    rw [h, pow_zero, one_mul, rank_leg h h', mul_assoc, ← zpow_natCast macT k,
      ← zpow_add₀ generic_macQ_macT.t_ne_zero]
    congr 2
    unfold k
    omega
  have hu := iota_one_sub_div (b i.succ) k 0 1 (by simp)
  refine ⟨_,w,⟨hu.1,by rw [hu.2]; simp [hook, k]⟩,hw,?_⟩
  rw [pow_zero, one_mul, pow_one, mul_sub w, hr]
  change (1 - w) / (1 - macT) * _ + _ = 0
  rw [← mul_assoc, ← neg_sub 1 macT, mul_neg,
    div_mul_cancel₀ _ (sub_ne_zero.mpr generic_macQ_macT.t_ne_one.symm)]
  ring

/-- `Interpolates a f` means some polynomial of degree at most `|a|` vanishes at all
interpolation points of size at most `|a|` other than `a`, and its degree-`|a|` component
reduces to `f`. No value at `a` is prescribed. -/
def Interpolates (a : Fin n → ℕ) (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ g : MvPolynomial (Fin n) QQt, g.totalDegree ≤ size a ∧
    (∀ b, size b ≤ size a → b ≠ a → eval (bar macQ macT b) g = 0) ∧
    Reduces (homogeneousComponent (size a) g) f

/-- If `a` ends in a positive part, a lift for `star a` gives a lift for `a` by creation.
Multiplying by a lift of the new first hook gives the `F` normalization. -/
theorem Interpolates.rotate {a : Fin (n+1) → ℕ} (ha : a (Fin.last n) ≠ 0)
    {f : MvPolynomial (Fin (n+1)) K} (hf : Interpolates (KnopInterp.star a) f) :
    Interpolates a (C (hook a (Fin.last n) 0) * raise f) := by
  obtain ⟨g,hd,hg,hr⟩ := hf
  obtain ⟨x,hx⟩ := hook_lift a (Fin.last n)
  have hs := size_star ha
  refine ⟨x • phi macQ macT n g, (totalDegree_smul_le _ _).trans
    ((totalDegree_phi_le _ _ _).trans (by omega)), ?_, ?_⟩
  · intro b hb hne
    rw [eval_smul', eval_phi_bar _ _ generic_macQ_macT.q_ne_zero]
    split_ifs with h
    · rw [mul_zero]
    · rw [hg _ (by have := size_star h; omega) (fun e =>
        hne ((unstar_star h).symm.trans ((congrArg unstar e).trans (unstar_star ha)))),
        mul_zero, mul_zero]
  · rw [← hs, map_smul, ← smul_eq_C_mul]
    exact (hr.phi_top hd).smul hx

/-- If the degree-`d` component of `g` reduces to `f`, that of `heckeBar` applied to `g`
reduces to the adjacent swap of `f`. No regularity in other degrees is required. -/
theorem Reduces.heckeBar_top {g : MvPolynomial (Fin (n+1)) QQt} {f : MvPolynomial (Fin (n+1)) K}
    {d : ℕ} (hg : Reduces (homogeneousComponent d g) f) (i : Fin n) :
    Reduces (homogeneousComponent d (heckeBar macT i g)) (rename (stepSwap i) f) := by
  rw [homogeneousComponent_map_of_isHomogeneous (heckeBar macT i)
    (fun _ _ h => isHomogeneous_heckeBar _ _ h)]
  exact hg.heckeBar_swap i

/-- If an empty row precedes a positive row, the swap recurrence takes a lift at `b` to a lift
at the transposed composition. `ratio_lift` cancels the value at `b`, leaving only the swapped
point as a possible nonzero value. -/
theorem Interpolates.swap {b : Fin (n+1) → ℕ} {i : Fin n}
    (h : b i.castSucc = 0) (h' : 0 < b i.succ)
    {f : MvPolynomial (Fin (n+1)) K} (hf : Interpolates b f) :
    Interpolates (b ∘ stepSwap i)
      (C (hook b i.succ 0)⁻¹ * (C (hook b i.succ 0 - 1) * rename (stepSwap i) f + f)) := by
  obtain ⟨g,hd,hg,hr⟩ := hf
  -- Choose the two coefficients to cancel the value at the unswapped point.
  obtain ⟨u,w,hu,hw,he⟩ := ratio_lift h h'
  obtain ⟨x,hx⟩ := hook_lift b i.succ
  have hi := hx.1.inv (hx.2.symm ▸ hook_ne_zero b i.succ 0)
  rw [← map_inv₀, hx.2] at hi
  refine ⟨x⁻¹ • (u • heckeBar macT i g + w • g), ?_, ?_, ?_⟩ <;> rw [size_comp_perm]
  · exact (totalDegree_smul_le _ _).trans ((totalDegree_add _ _).trans (max_le
      ((totalDegree_smul_le _ _).trans ((totalDegree_heckeBar_le _ _ _).trans hd))
      ((totalDegree_smul_le _ _).trans hd)))
  · intro c hc hne
    rw [eval_smul', map_add, eval_smul', eval_smul']
    apply mul_eq_zero_of_right
    have hcg : eval (bar macQ macT (c ∘ stepSwap i)) g = 0 := by
      refine hg _ (by rw [size_comp_perm]; exact hc) fun e => hne ?_
      rw [← e]
      funext j
      simp [stepSwap]
    by_cases hc' : c = b
    · subst c
      have hh := eval_heckeBar_bar macQ macT b i g
      rw [← bar_comp_swap _ _ (show b i.castSucc ≠ b i.succ by omega), hcg, mul_zero, add_zero] at hh
      apply mul_left_cancel₀ (sub_ne_zero.mpr (bar_castSucc_ne_succ generic_macQ_macT b i))
      rw [mul_zero]
      linear_combination u * hh + eval (bar macQ macT b) g * he
    · rw [eval_heckeBar_eq_zero generic_macQ_macT (hg _ hc hc') hcg, hg _ hc hc']
      ring
  · rw [map_smul, map_add, map_smul, map_smul, ← smul_eq_C_mul, ← smul_eq_C_mul]
    have hr' := (((hr.heckeBar_top i).smul hu).add (hr.smul hw)).smul hi
    rwa [one_smul] at hr'

/-- For every composition in a nonempty alphabet, `nonsymF a` is the Jack limit of the
degree-`|a|` part of an interpolation lift at `a`. We lift both steps in the proof of
Knop–Sahi Theorem 5.1, p. 13. `nonsymF_monic_limit` later determines the scalar. -/
theorem nonsymF_interpolates (a : Fin (n+1) → ℕ) : Interpolates a (nonsymF a) := by
  induction a using nonsymF.induct with
  | case1 =>
    rw [nonsymF, dif_pos rfl]
    refine ⟨1, by simp, fun b hb hne => ?_, ?_⟩
    · exact (hne (eq_zero_of_size_eq_zero (by simpa [size] using hb))).elim
    · simpa [size] using (Reduces.one (σ := Fin (n+1)))
  | case2 a ha hz i b ih =>
    have hs : 0 < a i.castSucc ∧ a i.succ = 0 :=
      ⟨(exists_swap_decreasing_trailing_zeros a ha hz).choose_spec.1,
        (exists_swap_decreasing_trailing_zeros a ha hz).choose_spec.2.1⟩
    have h := Interpolates.swap (b := b) (i := i) (by simp [b,stepSwap,hs.2])
      (by simpa [b,stepSwap] using hs.1) ih
    rw [show b ∘ stepSwap i = a from funext fun j => by simp [b,stepSwap]] at h
    rw [nonsymF, dif_neg ha, dif_pos hz]
    exact h
  | case3 a ha hz ih =>
    rw [nonsymF, dif_neg ha, dif_neg hz]
    exact Interpolates.rotate hz ih

end SymFun.KnopSahi
