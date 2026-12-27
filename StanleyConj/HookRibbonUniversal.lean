import StanleyConj.HookRibbonSum

/-!
# The active factor with independent spans and gaps

Let a skew diagram `λ/ν` without a square of four cells have `p` ribbon components. The
Macdonald coefficient of a triple with a hook input is an explicit product times the active
factor `activeFactor p a β X Y` (`macPair_eq_outer_mul_activeFactor` in `HookRibbonFactor`). Its
nodes satisfy `X_b = q l_b Y_b` and `Y_b = t w_b X_{b+1}`, where the span `l_b` of component `b`
and the gap `w_b` after it are monomials in `q` and `t` (`PhysicalNodes`).

Here the spans, the gaps and the two plane characters are **independent variables**
(`HookVar`). The equivariant form of the expansion asks that the active factor be a sum of
monomials in these variables times `p² + 1` binomials `1 - m`, where each `m` is a monomial
involving `q` or `t` (`UniversalActiveExpansion`). This is the form of the equivariant
nonnegativity conjecture of `notes/geometric_symmetries/equivariant_macdonald.md`, §6.4, for
the active factor of a hook input. For the L family `ν = (2, 1^k)` the rank is `a = 1`, and the
statement `Geo.KWindowNonneg n` concerns the corresponding K-polynomial.

* `UniversalActiveExpansion.activeExpansion`: the equivariant expansion specializes to the hook
  expansion at every choice of physical nodes (`ActiveExpansion`).
* `UniversalActiveExpansion.dual`: the expansion of rank `b` gives the one of rank `a` when
  `a + b + 1 = p`. Exchanging `q` and `t` keeps the spans and the gaps.
* `universalActiveExpansion_zero`, `universalActiveExpansion_last`: the ranks `0` and `p - 1`,
  where the active factor is a product of `p² + 1` binomials.
* `UniversalActiveExpansion.exists_physical`, `UniversalActiveExpansion.macPair`: the expansion
  gives, for every triple `((r+1, 1^l), ν; λ)` whose skew diagram `λ/ν` is a union of `p`
  ribbons with active rank `a`, the Macdonald coefficient as `hookScalar r l` times `outer ν λ`
  times one fixed sum of monomials times `p² + 1` binomials at the physical values.

For `2 ≤ a` with `2 ≤ p - 1 - a` the expansion is not proved in Lean. `HookRibbonCircular`
reduces it to the face identity and a shelling of the circular complex `Δ_{a,b}`
(`Circular.universalActiveExpansion_of_circular`). The shelling is proved in
`HookRibbonIntervalPartitions`, so only the face identity `Circular.CircularFaceIdentity` is
missing. The results for every hook input in `HookRibbonNonnegativity` and `HookRibbonPhysical` use
the K-polynomial directly and do not need this expansion.

The written proof of the expansion for every rank is by GPT Astra 6.3 and is unpublished. It is
Theorem 8 of `mixed_hook_tours.md` with Lemma 2 of `mixed_hook_shells.md`, in Codex's notes at
`6a9e64d`. It uses a squarefree degeneration of a variety of pairs of matrices and a shelling of
its facets, and it gives the expansion in these independent variables. The reductions in this
file are ours.
-/

open Finsupp

noncomputable section

namespace SymFun.HookRibbon

/-- The independent variables of the active factor with `p` components: the two plane
characters `q`, `t`, the span `l_b` of each component and the gap `w_b` after it. The gap after
the last component does not occur. -/
inductive HookVar (p : ℕ) : Type
  /-- The plane character `q`. -/
  | q : HookVar p
  /-- The plane character `t`. -/
  | t : HookVar p
  /-- The span of a component. -/
  | span : Fin p → HookVar p
  /-- The gap after a component. -/
  | gap : Fin p → HookVar p
  deriving DecidableEq, Fintype

namespace HookVar

variable {p : ℕ}

/-- Exchanging `q` and `t`, which keeps the spans and the gaps. -/
def swap : HookVar p → HookVar p
  | q => t
  | t => q
  | span b => span b
  | gap b => gap b

@[simp]
theorem swap_swap (v : HookVar p) : v.swap.swap = v := by
  cases v <;> rfl

theorem swap_injective : Function.Injective (swap (p := p)) :=
  Function.LeftInverse.injective swap_swap

end HookVar

variable {p : ℕ}

/-! ### Monomials -/

section Field

variable {F : Type*} [Field F]

/-- The monomial `∏_v g_v^{α_v}` at the values `g`. -/
def mono (g : HookVar p → F) (α : HookVar p →₀ ℕ) : F :=
  α.prod fun v k => g v ^ k

@[simp]
theorem mono_zero (g : HookVar p → F) : mono g 0 = 1 := by
  simp [mono]

theorem mono_add (g : HookVar p → F) (α β : HookVar p →₀ ℕ) :
    mono g (α + β) = mono g α * mono g β :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

@[simp]
theorem mono_single (g : HookVar p → F) (v : HookVar p) (k : ℕ) :
    mono g (single v k) = g v ^ k :=
  Finsupp.prod_single_index (pow_zero _)

theorem mono_sum (g : HookVar p → F) {ι : Type*} (s : Finset ι) (f : ι → HookVar p →₀ ℕ) :
    mono g (∑ i ∈ s, f i) = ∏ i ∈ s, mono g (f i) :=
  (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _).symm

theorem mono_ne_zero {g : HookVar p → F} (hg : ∀ v, g v ≠ 0) (α : HookVar p →₀ ℕ) :
    mono g α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hg v)

theorem mono_eq_prod (g : HookVar p → F) (α : HookVar p →₀ ℕ) :
    mono g α = ∏ v, g v ^ α v :=
  Finsupp.prod_fintype α _ fun _ => pow_zero _

/-- The Laurent monomial `∏_v g_v^{a_v}` with integral exponents. -/
def zmono (g : HookVar p → F) (a : HookVar p → ℤ) : F := ∏ v, g v ^ a v

@[simp]
theorem zmono_zero (g : HookVar p → F) : zmono g 0 = 1 := by
  simp [zmono]

theorem zmono_add {g : HookVar p → F} (hg : ∀ v, g v ≠ 0) (a b : HookVar p → ℤ) :
    zmono g (a + b) = zmono g a * zmono g b := by
  simp only [zmono, Pi.add_apply, zpow_add₀ (hg _), Finset.prod_mul_distrib]

theorem zmono_neg {g : HookVar p → F} (a : HookVar p → ℤ) :
    zmono g (-a) = (zmono g a)⁻¹ := by
  simp only [zmono, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem zmono_sub {g : HookVar p → F} (hg : ∀ v, g v ≠ 0) (a b : HookVar p → ℤ) :
    zmono g (a - b) = zmono g a / zmono g b := by
  rw [sub_eq_add_neg, zmono_add hg, zmono_neg, div_eq_mul_inv]

theorem zmono_smul (g : HookVar p → F) (k : ℤ) (a : HookVar p → ℤ) :
    zmono g (k • a) = zmono g a ^ k := by
  simp only [zmono, Pi.smul_apply, smul_eq_mul, mul_comm k, zpow_mul, Finset.prod_zpow]

theorem zmono_sum {g : HookVar p → F} (hg : ∀ v, g v ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → HookVar p → ℤ) : zmono g (∑ i ∈ s, f i) = ∏ i ∈ s, zmono g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmono_add hg, ih]

/-- A monomial is the Laurent monomial of its exponents. -/
theorem mono_eq_zmono (g : HookVar p → F) (α : HookVar p →₀ ℕ) :
    mono g α = zmono g fun v => (α v : ℤ) := by
  simp only [mono_eq_prod, zmono, zpow_natCast]

/-- Exchanging `q` and `t` in the exponents. -/
def swapExp (α : HookVar p →₀ ℕ) : HookVar p →₀ ℕ :=
  α.mapDomain HookVar.swap

theorem mono_swapExp (g : HookVar p → F) (α : HookVar p →₀ ℕ) :
    mono g (swapExp α) = mono (fun v => g v.swap) α :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem swapExp_apply (α : HookVar p →₀ ℕ) (v : HookVar p) : swapExp α v = α v.swap := by
  conv_lhs => rw [← HookVar.swap_swap v]
  exact Finsupp.mapDomain_apply HookVar.swap_injective α v.swap

/-! ### Hook sums -/

/-- The value of a list of terms `(α, B)`: the sum of `g^α ∏_{β ∈ B} (1 - g^β)`. -/
def hookSum (g : HookVar p → F) (M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))) :
    F :=
  (M.map fun e => mono g e.1 * (e.2.map fun β => 1 - mono g β).prod).sum

/-- Each term has `d` binomials, and each binomial monomial involves `q` or `t`. -/
def HookData (d : ℕ) (M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))) : Prop :=
  ∀ e ∈ M, e.2.card = d ∧ ∀ β ∈ e.2, β HookVar.q ≠ 0 ∨ β HookVar.t ≠ 0

/-- Exchanging `q` and `t` in all exponents of the terms. -/
def swapTerms (M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))) :
    Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ)) :=
  M.map fun e => (swapExp e.1, e.2.map swapExp)

theorem hookSum_swapTerms (g : HookVar p → F)
    (M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))) :
    hookSum g (swapTerms M) = hookSum (fun v => g v.swap) M := by
  simp only [hookSum, swapTerms, Multiset.map_map, Function.comp_def, mono_swapExp]

theorem HookData.swapTerms {d : ℕ} {M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))}
    (h : HookData d M) : HookData d (SymFun.HookRibbon.swapTerms M) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Multiset.mem_map.mp he
  refine ⟨by simpa using (h e' he').1, fun β hβ => ?_⟩
  obtain ⟨β', hβ', rfl⟩ := Multiset.mem_map.mp hβ
  rw [swapExp_apply, swapExp_apply]
  exact (h e' he').2 β' hβ' |>.symm

end Field

/-! ### The universal nodes -/

/-- The variable `span k` for `k < p`, and `q` otherwise. -/
def spanAt (k : ℕ) : HookVar p := if h : k < p then .span ⟨k, h⟩ else .q

/-- The variable `gap k` for `k < p`, and `q` otherwise. -/
def gapAt (k : ℕ) : HookVar p := if h : k < p then .gap ⟨k, h⟩ else .q

/-- The exponent of `Y_k / Y_{k+1} = t w_k q l_{k+1}`. -/
def step (k : ℕ) : HookVar p →₀ ℕ :=
  single HookVar.t 1 + single (gapAt k) 1 + single HookVar.q 1 + single (spanAt (k + 1)) 1

/-- The exponent of the node `Y_i`, normalized by `Y_{p-1} = 1`. -/
def yExp (i : ℕ) : HookVar p →₀ ℕ := ∑ k ∈ Finset.Ico i (p - 1), step k

/-- The exponent of the node `X_i = q l_i Y_i`. -/
def xExp (i : ℕ) : HookVar p →₀ ℕ := single HookVar.q 1 + single (spanAt i) 1 + yExp i

/-- The exponent of `X_i / Y_j` for `i ≤ j`. -/
def upExp (i j : ℕ) : HookVar p →₀ ℕ :=
  single HookVar.q 1 + single (spanAt i) 1 + ∑ k ∈ Finset.Ico i j, step k

/-- The exponent of `Y_j / X_i` for `j < i`. -/
def downExp (i j : ℕ) : HookVar p →₀ ℕ :=
  single HookVar.t 1 + single (gapAt (i - 1)) 1 + ∑ k ∈ Finset.Ico j (i - 1), step k

/-- The exponents of the `p²` binomials of the unit factor. -/
def unitExp (c : Fin p × Fin p) : HookVar p →₀ ℕ :=
  if c.1 ≤ c.2 then upExp c.1 c.2 else downExp c.1 c.2

/-- The exponent of the node product `D = ∏_b X_b / (β Y_b) = ∏_b t l_b`. -/
def dExp : HookVar p →₀ ℕ :=
  ∑ b ∈ Finset.range p, (single HookVar.t 1 + single (spanAt b) 1)

theorem upExp_q (i j : ℕ) : upExp (p := p) i j HookVar.q ≠ 0 := by
  simp only [upExp, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

theorem downExp_t (i j : ℕ) : downExp (p := p) i j HookVar.t ≠ 0 := by
  simp only [downExp, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

theorem dExp_t (hp : 0 < p) : dExp (p := p) HookVar.t ≠ 0 := by
  intro h
  rw [dExp, Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at h
  have h0 := h 0 (Finset.mem_range.mpr hp)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0
  omega

theorem xExp_eq {i j : ℕ} (hij : i ≤ j) (hj : j < p) :
    xExp (p := p) i = upExp i j + yExp j := by
  simp only [xExp, upExp, yExp]
  rw [← Finset.sum_Ico_consecutive (step (p := p)) hij (show j ≤ p - 1 by omega)]
  abel

theorem yExp_eq {i j : ℕ} (hji : j < i) (hi : i < p) :
    yExp (p := p) j = downExp i j + xExp i := by
  have h1 := Finset.sum_Ico_consecutive (step (p := p)) hji.le (show i ≤ p - 1 by omega)
  have h2 : ∑ k ∈ Finset.Ico j i, step (p := p) k =
      ∑ k ∈ Finset.Ico j (i - 1), step k + step (i - 1) := by
    have := Finset.sum_Ico_succ_top (show j ≤ i - 1 by omega) (step (p := p))
    rwa [Nat.sub_add_cancel (show 1 ≤ i by omega)] at this
  have hs : step (p := p) (i - 1) = single HookVar.t 1 + single (gapAt (i - 1)) 1 +
      single HookVar.q 1 + single (spanAt i) 1 := by
    rw [step, Nat.sub_add_cancel (show 1 ≤ i by omega)]
  simp only [yExp, downExp, xExp]
  rw [← h1, h2, hs]
  abel

/-- The exponent of `X_i / X_j` for `i < j`. -/
def leftExp (i j : ℕ) : HookVar p →₀ ℕ :=
  single (spanAt i) 1 + ∑ k ∈ Finset.Ico i (j - 1), step k + single HookVar.t 1 +
    single (gapAt (j - 1)) 1 + single HookVar.q 1

theorem leftExp_q (i j : ℕ) : leftExp (p := p) i j HookVar.q ≠ 0 := by
  simp only [leftExp, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

theorem xExp_eq_left {i j : ℕ} (hij : i < j) (hj : j < p) :
    xExp (p := p) i = leftExp i j + xExp j := by
  have h1 := Finset.sum_Ico_consecutive (step (p := p)) (show i ≤ j - 1 by omega)
    (show j - 1 ≤ p - 1 by omega)
  have h2 : ∑ k ∈ Finset.Ico (j - 1) (p - 1), step (p := p) k =
      step (j - 1) + ∑ k ∈ Finset.Ico j (p - 1), step k := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (show j - 1 < p - 1 by omega),
      Nat.sub_add_cancel (show 1 ≤ j by omega)]
  have hs : step (p := p) (j - 1) = single HookVar.t 1 + single (gapAt (j - 1)) 1 +
      single HookVar.q 1 + single (spanAt j) 1 := by
    rw [step, Nat.sub_add_cancel (show 1 ≤ j by omega)]
  simp only [xExp, yExp, leftExp]
  rw [← h1, h2, hs]
  abel

theorem yExp_eq_right {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p - 1) :
    yExp (p := p) i = (∑ k ∈ Finset.Ico i j, step k) + yExp j := by
  simp only [yExp]
  rw [Finset.sum_Ico_consecutive _ hij hj]

theorem sum_step_t {i j : ℕ} (hij : i < j) :
    (∑ k ∈ Finset.Ico i j, step (p := p) k) HookVar.t ≠ 0 := by
  rw [Finset.sum_eq_sum_Ico_succ_bot hij, Finsupp.add_apply]
  simp only [step, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

section Field

variable {F : Type*} [Field F]

/-- The node `X_i` at the values `g`. -/
def nodeXU (g : HookVar p → F) (i : Fin p) : F := mono g (xExp i)

/-- The node `Y_i` at the values `g`. -/
def nodeYU (g : HookVar p → F) (i : Fin p) : F := mono g (yExp i)

variable {g : HookVar p → F}

theorem nodeXU_div_nodeYU (hg : ∀ v, g v ≠ 0) {i j : Fin p} (hij : i ≤ j) :
    nodeXU g i / nodeYU g j = mono g (upExp i j) := by
  rw [nodeXU, nodeYU, xExp_eq (Fin.le_iff_val_le_val.mp hij) j.isLt, mono_add,
    mul_div_assoc, div_self (mono_ne_zero hg _), mul_one]

theorem nodeYU_div_nodeXU (hg : ∀ v, g v ≠ 0) {i j : Fin p} (hji : j < i) :
    nodeYU g j / nodeXU g i = mono g (downExp i j) := by
  rw [nodeXU, nodeYU, yExp_eq (Fin.lt_def.mp hji) i.isLt, mono_add,
    mul_div_assoc, div_self (mono_ne_zero hg _), mul_one]

theorem nodeXU_eq (i : Fin p) : nodeXU g i = g HookVar.q * g (spanAt i) * nodeYU g i := by
  rw [nodeXU, nodeYU, xExp, mono_add, mono_add, mono_single, mono_single, pow_one, pow_one]

theorem nodeProd_nodeXU (hg : ∀ v, g v ≠ 0) :
    nodeProd p (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) = mono g dExp := by
  rw [nodeProd, dExp, mono_sum, ← Fin.prod_univ_eq_prod_range
    (fun b => mono g (single HookVar.t 1 + single (spanAt b) 1)) p]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hy := mono_ne_zero hg (yExp (p := p) b)
  have hq := hg HookVar.q
  have ht := hg HookVar.t
  rw [nodeXU_eq, mono_add, mono_single, mono_single, pow_one, pow_one]
  rw [nodeYU]
  field_simp

/-- **Admissible values.** The values are nonzero, `g q ≠ g t`, and no monomial with a positive
power of `q` or of `t` has the value one. The independent variables of the field of rational
functions are admissible. So are the values at a physical choice of nodes
(`admissible_physicalValues`). -/
structure Admissible (g : HookVar p → F) : Prop where
  /-- The values are nonzero. -/
  ne_zero : ∀ v, g v ≠ 0
  /-- The two plane characters have different values. -/
  q_ne_t : g HookVar.q ≠ g HookVar.t
  /-- A monomial with a positive power of `q` or of `t` is not one. -/
  mono_ne_one : ∀ e : HookVar p →₀ ℕ, (e HookVar.q ≠ 0 ∨ e HookVar.t ≠ 0) → mono g e ≠ 1

namespace Admissible

variable (hA : Admissible g)
include hA

theorem one_sub_ne_zero {e : HookVar p →₀ ℕ} (he : e HookVar.q ≠ 0 ∨ e HookVar.t ≠ 0) :
    1 - mono g e ≠ 0 :=
  sub_ne_zero.mpr (hA.mono_ne_one e he).symm

theorem mono_mul_ne_self {e : HookVar p →₀ ℕ} (he : e HookVar.q ≠ 0 ∨ e HookVar.t ≠ 0)
    {x : F} (hx : x ≠ 0) : mono g e * x ≠ x := fun h =>
  hA.mono_ne_one e he (mul_right_cancel₀ hx (h.trans (one_mul x).symm))

/-- At admissible values the universal nodes are distinct. -/
theorem distinct : DistinctNodes (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) := by
  have hg := hA.ne_zero
  have hq := hg HookVar.q
  have ht := hg HookVar.t
  have hlt : ∀ i j : Fin p, i < j → nodeXU g i ≠ nodeXU g j := by
    intro i j hij he
    rw [nodeXU, nodeXU, xExp_eq_left (Fin.lt_def.mp hij) j.isLt, mono_add] at he
    exact hA.mono_mul_ne_self (Or.inl (leftExp_q _ _)) (mono_ne_zero hg _) he
  refine ⟨div_ne_zero hq ht, fun i => mono_ne_zero hg _, fun i => mono_ne_zero hg _, ?_, ?_, ?_⟩
  · intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd he (hlt i j hij)
    · exact hij
    · exact absurd he.symm (hlt j i hij)
  · intro i j he
    rcases le_or_gt i j with hij | hji
    · have h1 := nodeXU_div_nodeYU hg hij
      rw [he, div_self (show nodeYU g j ≠ 0 from mono_ne_zero hg _)] at h1
      exact hA.mono_ne_one _ (Or.inl (upExp_q _ _)) h1.symm
    · have h1 := nodeYU_div_nodeXU hg hji
      rw [← he, div_self (show nodeXU g i ≠ 0 from mono_ne_zero hg _)] at h1
      exact hA.mono_ne_one _ (Or.inr (downExp_t _ _)) h1.symm
  · intro i j he
    have hy := mono_ne_zero hg (yExp (p := p) j)
    rcases le_or_gt i j with hij | hji
    · have h1 := nodeXU_div_nodeYU hg hij
      rw [he, nodeYU, mul_div_assoc, div_self hy, mul_one, upExp, add_assoc, mono_add,
        mono_single, pow_one] at h1
      refine hA.mono_ne_one (single HookVar.t 1 + (single (spanAt i) 1 +
        ∑ k ∈ Finset.Ico (i : ℕ) j, step k)) (Or.inr (by simp)) ?_
      rw [mono_add, mono_single, pow_one]
      field_simp at h1
      exact h1.symm
    · have h1 := nodeYU_div_nodeXU hg hji
      rw [he, nodeYU, downExp, add_assoc, mono_add, mono_single, pow_one] at h1
      refine hA.mono_ne_one (single HookVar.q 1 + (single (gapAt (i - 1 : ℕ)) 1 +
        ∑ k ∈ Finset.Ico (j : ℕ) (i - 1), step k)) (Or.inl (by simp)) ?_
      rw [mono_add, mono_single, pow_one]
      field_simp at h1
      exact h1.symm

/-- At admissible values the nodes `Y` are distinct. -/
theorem Y_injective : Function.Injective (nodeYU g) := by
  have hg := hA.ne_zero
  have hlt : ∀ i j : Fin p, i < j → nodeYU g i ≠ nodeYU g j := by
    intro i j hij he
    rw [nodeYU, nodeYU, yExp_eq_right (Fin.lt_def.mp hij).le (by omega), mono_add] at he
    exact hA.mono_mul_ne_self (Or.inr (sum_step_t (Fin.lt_def.mp hij))) (mono_ne_zero hg _) he
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd he (hlt i j hij)
  · exact hij
  · exact absurd he.symm (hlt j i hij)

/-- Exchanging `q` and `t` keeps admissibility. -/
theorem swap : Admissible fun v => g v.swap where
  ne_zero v := hA.ne_zero _
  q_ne_t h := hA.q_ne_t h.symm
  mono_ne_one e he := by
    rw [← mono_swapExp]
    refine hA.mono_ne_one _ ?_
    rw [swapExp_apply, swapExp_apply]
    exact he.symm

end Admissible

end Field

/-! ### The statement -/

/-- **The equivariant expansion of the active factor.** There is one list of terms
`g^α ∏_{β ∈ B} (1 - g^β)`, with `p² + 1` binomials in each term and each `β` involving `q` or `t`,
whose value is the active factor of rank `a` at the universal nodes for every admissible choice
of values `g` in a field. Taking `g` to be the independent variables shows that this is an
identity of rational functions in `q`, `t`, the spans and the gaps.

The written proof by GPT Astra 6.3 gives this for every `a < p` (`mixed_hook_tours.md`, §7,
Theorem 8, with `mixed_hook_shells.md`, §3, Lemma 2 and (4), at `6a9e64d`). Lean proves it for
`a ≤ 1`, for `p - 2 ≤ a` and for `p ≤ 4`, and reduces the other ranks to the two parts of
`Circular.CircularInputs`. The shelling is proved in all ranks (`Circular.circularShelling_holds`).
The face identity is not proved in Lean. -/
def UniversalActiveExpansion (p a : ℕ) : Prop :=
  ∃ M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ)),
    HookData (p ^ 2 + 1) M ∧
      ∀ (F : Type) [Field F] (g : HookVar p → F), Admissible g →
        activeFactor p a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) = hookSum g M

section Field

variable {F : Type*} [Field F]

/-- The active factor depends only on the ratios of the nodes. -/
theorem activeFactor_smul (a : ℕ) (β : F) (X Y : Fin p → F) {c : F} (hc : c ≠ 0) :
    activeFactor p a β (fun i => c * X i) (fun i => c * Y i) = activeFactor p a β X Y := by
  simp only [activeFactor, unitFactor, chi, nodeProd, mul_div_mul_left _ _ hc,
    mul_left_comm β c]

/-- **The rank zero.** The active factor is the unit factor times `1 - D`, a product of
`p² + 1` binomials at the universal nodes. -/
theorem universalActiveExpansion_zero (hp : 0 < p) : UniversalActiveExpansion p 0 := by
  classical
  refine ⟨{(0, (Finset.univ : Finset (Fin p × Fin p)).val.map unitExp + {dExp})}, ?_, ?_⟩
  · intro x hx
    rw [Multiset.mem_singleton] at hx
    subst hx
    refine ⟨by simp [Finset.card_univ, sq], fun β hβ => ?_⟩
    rcases Multiset.mem_add.mp hβ with hβ | hβ
    · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hβ
      unfold unitExp
      split_ifs
      · exact Or.inl (upExp_q _ _)
      · exact Or.inr (downExp_t _ _)
    · rw [Multiset.mem_singleton] at hβ
      subst hβ
      exact Or.inr (dExp_t hp)
  · intro F _ g hA
    have hg := hA.ne_zero
    simp only [hookSum, Multiset.map_singleton, Multiset.sum_singleton, mono_zero, one_mul,
      Multiset.map_add, Multiset.prod_add, Multiset.prod_singleton, Multiset.map_map,
      Function.comp_def]
    rw [activeFactor_zero, ← nodeProd_nodeXU hg, unitFactor, Finset.prod_eq_multiset_prod]
    congr 2
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [unitExp]
    split_ifs with hc
    · rw [nodeXU_div_nodeYU hg hc]
    · rw [nodeYU_div_nodeXU hg (lt_of_not_ge hc)]

theorem swapExp_step {k : ℕ} (hk : k + 1 < p) : swapExp (step (p := p) k) = step k := by
  simp only [step, swapExp, Finsupp.mapDomain_add, Finsupp.mapDomain_single, spanAt, gapAt,
    hk, show k < p by omega, ↓reduceDIte, HookVar.swap]
  abel

theorem swapExp_yExp (i : ℕ) : swapExp (yExp (p := p) i) = yExp i := by
  rw [yExp, swapExp, Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun k hk => swapExp_step (by simp at hk; omega)

theorem swap_spanAt (i : Fin p) : (spanAt (p := p) i).swap = spanAt i := by
  simp [spanAt, i.isLt, HookVar.swap]

/-- **The exchange of the two ranks.** For `a + b + 1 = p`, the equivariant expansion of rank `b`
gives the one of rank `a`. The values `g ∘ swap` exchange `q` and `t` and keep the spans and
gaps. Their nodes are `β⁻¹ X` and `Y`, which have the ratios of the nodes `X` and `β Y` of
`activeFactor_dual`. -/
theorem UniversalActiveExpansion.dual {a b : ℕ} (hab : a + b + 1 = p)
    (h : UniversalActiveExpansion p b) : UniversalActiveExpansion p a := by
  obtain ⟨M, hM, hval⟩ := h
  refine ⟨swapTerms M, hM.swapTerms, fun F _ g hA => ?_⟩
  have hg := hA.ne_zero
  have hd := hA.distinct
  have hq0 := hg HookVar.q
  have ht0 := hg HookVar.t
  have hb : g HookVar.q / g HookVar.t ≠ 0 := div_ne_zero hq0 ht0
  have hY : nodeYU (fun v => g v.swap) = nodeYU g := by
    funext i
    rw [nodeYU, nodeYU, ← mono_swapExp, swapExp_yExp]
  have hX : nodeXU (fun v => g v.swap) = fun i => (g HookVar.q / g HookVar.t)⁻¹ * nodeXU g i := by
    funext i
    rw [nodeXU_eq, nodeXU_eq, hY]
    simp only [swap_spanAt]
    simp only [HookVar.swap]
    field_simp
  have hq : g (HookVar.q.swap) / g (HookVar.t.swap) = (g HookVar.q / g HookVar.t)⁻¹ := by
    simp [HookVar.swap]
  have h1 := hval F (fun v => g v.swap) hA.swap
  rw [hq, hX, hY] at h1
  rw [hookSum_swapTerms, activeFactor_dual hd hab, ← activeFactor_smul b _ (nodeXU g)
    (fun j => g HookVar.q / g HookVar.t * nodeYU g j) (inv_ne_zero hb)]
  simp only [inv_mul_cancel_left₀ hb]
  exact h1

/-- **The rank `p - 1`.** By the exchange of ranks from `universalActiveExpansion_zero`. -/
theorem universalActiveExpansion_last (a : ℕ) : UniversalActiveExpansion (a + 1) a :=
  (universalActiveExpansion_zero (Nat.succ_pos a)).dual (by omega)

end Field

/-! ### Physical nodes -/

/-- A sum of hook expansions of order `d` is a hook expansion of order `d`. -/
theorem _root_.SymFun.HasHookExpansion.add {d : ℕ} {x y : QQt} (hx : HasHookExpansion d x)
    (hy : HasHookExpansion d y) : HasHookExpansion d (x + y) := by
  rw [HasHookExpansion, mul_add]
  exact HasMixedDifferenceExpansion.add hx hy

/-- A sum over a multiset of hook expansions of order `d`. -/
theorem _root_.SymFun.HasHookExpansion.multiset_sum {d : ℕ} (s : Multiset QQt)
    (h : ∀ x ∈ s, HasHookExpansion d x) : HasHookExpansion d s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using HasHookExpansion.zero d
  | cons x s ih =>
    rw [Multiset.sum_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- A product over a multiset of factors with hook expansions of order one. -/
theorem _root_.SymFun.HasHookExpansion.multiset_prod (s : Multiset QQt)
    (h : ∀ x ∈ s, HasHookExpansion 1 x) : HasHookExpansion (Multiset.card s) s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using HasHookExpansion.one
  | cons x s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (h x (by simp)).mul (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- The values of the variables at physical nodes: `q`, `t`, the spans `X_b / (q Y_b)` and the
gaps `Y_b / (t X_{b+1})`. -/
def physicalValues (X Y : Fin p → QQt) : HookVar p → QQt
  | .q => macQ
  | .t => macT
  | .span b => X b / (macQ * Y b)
  | .gap b => if h : b.val + 1 < p then Y b / (macT * X ⟨b.val + 1, h⟩) else 1

theorem isMono_physicalValues {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) (v : HookVar p) :
    IsMono (physicalValues X Y v) := by
  cases v with
  | q => exact IsMono.q
  | t => exact IsMono.t
  | span b => exact h.1 b
  | gap b =>
    simp only [physicalValues]
    split_ifs with hb
    · exact h.2 b _ rfl
    · exact IsMono.one

theorem isMono_pow {x : QQt} (hx : IsMono x) (k : ℕ) : IsMono (x ^ k) := by
  induction k with
  | zero => simpa using IsMono.one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

theorem isMono_mono {g : HookVar p → QQt} (hg : ∀ v, IsMono (g v)) (α : HookVar p →₀ ℕ) :
    IsMono (mono g α) := by
  unfold mono Finsupp.prod
  exact IsMono.prod _ fun v _ => isMono_pow (hg v) _

/-- `q ≠ t` in the field of rational functions. -/
theorem macQ_ne_macT : macQ ≠ macT := by
  intro h
  have h1 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt h
  exact absurd (MvPolynomial.X_injective h1) (by decide)

/-- At physical nodes a monomial in the variables is `q^u t^v` with `u` at least its power of
`q` and `v` at least its power of `t`. -/
theorem mono_physical {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) (e : HookVar p →₀ ℕ) :
    ∃ u v : ℕ, e HookVar.q ≤ u ∧ e HookVar.t ≤ v ∧
      mono (physicalValues X Y) e = macQ ^ u * macT ^ v := by
  classical
  have hqt : HookVar.t ∈ ({HookVar.q}ᶜ : Finset (HookVar p)) := by simp
  obtain ⟨a, b, hab⟩ := IsMono.prod (({HookVar.q}ᶜ : Finset (HookVar p)) \ {HookVar.t})
    (f := fun v => physicalValues X Y v ^ e v) fun v _ => isMono_pow (isMono_physicalValues h v) _
  refine ⟨e HookVar.q + a, e HookVar.t + b, by omega, by omega, ?_⟩
  rw [mono_eq_prod, Fintype.prod_eq_mul_prod_compl HookVar.q,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hqt, hab]
  simp only [physicalValues]
  ring

/-- **Physical values are admissible.** -/
theorem admissible_physicalValues {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) :
    Admissible (physicalValues X Y) where
  ne_zero v := (isMono_physicalValues h v).ne_zero
  q_ne_t := macQ_ne_macT
  mono_ne_one e he := by
    obtain ⟨u, v, hu, hv, heq⟩ := mono_physical h e
    rw [heq]
    intro h1
    exact one_sub_macQ_pow_mul_macT_pow_ne_zero (i := u) (j := v) (by omega)
      (by rw [h1, sub_self])

theorem mono_yExp_physical {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) (hp : 0 < p) :
    ∀ m i (hi : i + m = p - 1),
      mono (physicalValues X Y) (yExp i) = Y ⟨i, by omega⟩ / Y ⟨p - 1, by omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = p - 1 := by omega
    rw [yExp, Finset.Ico_self, Finset.sum_empty, mono_zero, div_self (h.Y_ne_zero _)]
  | succ m ih =>
    intro i hi
    have hi' : i + 1 < p := by omega
    rw [yExp, Finset.sum_eq_sum_Ico_succ_bot (show i < p - 1 by omega), mono_add, ← yExp,
      ih (i + 1) (by omega)]
    have hy := h.Y_ne_zero ⟨i + 1, hi'⟩
    have hx := h.X_ne_zero ⟨i + 1, hi'⟩
    have hyl := h.Y_ne_zero ⟨p - 1, by omega⟩
    have hq := macQ_ne_zero
    have ht := macT_ne_zero
    simp only [step, mono_add, mono_single, pow_one, spanAt, gapAt, hi',
      show i < p by omega, ↓reduceDIte, physicalValues]
    field_simp

theorem nodeYU_physical {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) (hp : 0 < p) (i : Fin p) :
    nodeYU (physicalValues X Y) i = Y i / Y ⟨p - 1, by omega⟩ :=
  mono_yExp_physical h hp (p - 1 - i) i (by omega)

theorem nodeXU_physical {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) (hp : 0 < p) (i : Fin p) :
    nodeXU (physicalValues X Y) i = X i / Y ⟨p - 1, by omega⟩ := by
  rw [nodeXU_eq, nodeYU_physical h hp]
  simp only [spanAt, i.isLt, ↓reduceDIte]
  have hy := h.Y_ne_zero i
  have hyl := h.Y_ne_zero ⟨p - 1, by omega⟩
  have hq := macQ_ne_zero
  simp only [physicalValues, Fin.eta]
  field_simp

/-- **Specialization to physical nodes.** The sum of an equivariant expansion of the active
factor, evaluated at the physical values of the variables, is the active factor at every choice
of physical nodes. One sum `M` serves all physical nodes with `p` components. -/
theorem UniversalActiveExpansion.exists_physical {a : ℕ} (h : UniversalActiveExpansion p a) :
    ∃ M, HookData (p ^ 2 + 1) M ∧ ∀ X Y : Fin p → QQt, PhysicalNodes p X Y →
      activeFactor p a (macQ / macT) X Y = hookSum (physicalValues X Y) M := by
  obtain ⟨M, hM, hval⟩ := h
  refine ⟨M, hM, fun X Y hXY => ?_⟩
  have hA := admissible_physicalValues hXY
  have hq : physicalValues X Y HookVar.q / physicalValues X Y HookVar.t = macQ / macT := rfl
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · have h1 := hval QQt (physicalValues X Y) hA
      rwa [hq, show nodeXU (physicalValues X Y) = X from funext fun i => i.elim0,
        show nodeYU (physicalValues X Y) = Y from funext fun i => i.elim0] at h1
    · have hyl := hXY.Y_ne_zero ⟨p - 1, by omega⟩
      have hc := inv_ne_zero hyl
      have hX : nodeXU (physicalValues X Y) = fun i => (Y ⟨p - 1, by omega⟩)⁻¹ * X i := by
        funext i
        rw [nodeXU_physical hXY hp, div_eq_inv_mul]
      have hY : nodeYU (physicalValues X Y) = fun i => (Y ⟨p - 1, by omega⟩)⁻¹ * Y i := by
        funext i
        rw [nodeYU_physical hXY hp, div_eq_inv_mul]
      have h1 := hval QQt (physicalValues X Y) hA
      rwa [hq, hX, hY, activeFactor_smul a _ X Y hc] at h1

/-- **Specialization to physical nodes.** The equivariant expansion of the active factor gives
its hook expansion at every choice of physical nodes. -/
theorem UniversalActiveExpansion.activeExpansion {a : ℕ} (h : UniversalActiveExpansion p a) :
    ActiveExpansion p a := by
  obtain ⟨M, hM, hval⟩ := h.exists_physical
  intro X Y hXY
  rw [hval X Y hXY, hookSum]
  refine HasHookExpansion.multiset_sum _ fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hx
  have hcard := (hM e he).1
  have h2 := (HasHookExpansion.of_isMono (isMono_mono (isMono_physicalValues hXY) e.1)).mul
    (HasHookExpansion.multiset_prod (e.2.map fun β => 1 - mono (physicalValues X Y) β)
      fun y hy => by
        obtain ⟨β, -, rfl⟩ := Multiset.mem_map.mp hy
        exact .one_sub_of_isMono (isMono_mono (isMono_physicalValues hXY) β))
  rwa [Multiset.card_map, hcard, zero_add] at h2

/-- **The equivariant expansion of the Macdonald coefficient for hook inputs.** Assume the
equivariant expansion of the active factor with `p` components and rank `a`. Then one sum `M` of
monomials times `p² + 1` binomials serves every triple with these invariants. Let `P` be a monic
Macdonald family and let `λ/ν` have no square of four cells, `|λ| = |ν| + r + l + 1`, `p`
components and `a + l + 1` active rows. Then the Macdonald coefficient of `((r+1, 1^l), ν; λ)` is
`hookScalar r l` times the outside factor times the value of `M` at the physical values of the
nodes of `λ/ν`: `q`, `t`, the spans `X_b/(q Y_b)` and the gaps `Y_b/(t X_{b+1})`.

This is the equivariant nonnegativity of `notes/geometric_symmetries/equivariant_macdonald.md`,
§6.4, for hook inputs: the expansion is one identity in independent variables, and each triple
gives a specialization of it. The factorization is `macPair_eq_outer_mul_activeFactor`. -/
theorem UniversalActiveExpansion.macPair {a : ℕ} (h : UniversalActiveExpansion p a) :
    ∃ M, HookData (p ^ 2 + 1) M ∧
      ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
        ∀ (r l : ℕ) (ν lam : YoungDiagram) (hp : (tops ν lam).card = p), Rib ν lam →
          lam.size = ν.size + (l + 1) + r → a + (l + 1) = (actRows ν lam).card →
          macPair macQ macT P (hookShape r l) ν lam = hookScalar r l * outer ν lam *
            hookSum (physicalValues (fun i => nodeX ν lam (Fin.cast hp.symm i))
              fun i => nodeY ν lam (Fin.cast hp.symm i)) M := by
  obtain ⟨M, hM, hval⟩ := h.exists_physical
  refine ⟨M, hM, fun P hP r l ν lam hp hrib hsize ha => ?_⟩
  subst hp
  rw [macPair_eq_outer_mul_activeFactor hookSum_holds hP hrib hsize ha, hval _ _ physicalNodes]
  rfl

end SymFun.HookRibbon
