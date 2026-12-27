import StanleyConj.HookRibbonActiveSeries

/-!
# The circular complex of ranks `a` and `b`

The written proof of the equivariant expansion of the active factor for every rank
(`mixed_hook_tours.md`, Theorem 8, and `mixed_hook_shells.md`, §§2–4, in Codex's notes at
`6a9e64d`; by GPT Astra 6.3, unpublished) uses a simplicial complex `Δ_{a,b}`, the complex of
the squarefree initial ideal of the variety `Z_{a,b}` of pairs of square matrices of size
`p = a + b + 1` with `AB = BA = 0`, `rank A ≤ a` and `rank B ≤ b` (`Zideal` in
`HookRibbonGerm`). This module defines `Δ_{a,b}` combinatorially, following the enumeration of
`check_mixed_hook_shells.py` at `6a9e64d`, which adapts `check_bdd_circular_{chains,facets}.py`
at `52e4bc7`.

* **Sites.** There are two lines, each with `p²` sites (`LSite`). A site of a line has a colour
  `t`, a source `i` and a target `j` with `i + t ≤ j`; colour `0` is a site `X_i → Y_j` and
  colour `1` a site `Y_i → X_j` on the line `X_0, Y_0, …, X_{p-1}, Y_{p-1}`.
* **Faces of a line** (`LineFace r₀ r₁`). A chain of colour `t` is a set of sites of that colour
  whose sources and targets increase together. A face has no chain of colour `0` longer than
  `r₀`, none of colour `1` longer than `r₁`, and no pair of nonempty chains of opposite colours
  with `k + h > max(j, v) - min(i, u + 1 - t) + 1`, where the first chain has colour `t`, length
  `k`, first source `i` and last source `j`, and the second has length `h`, first source `u` and
  last target `v`.
* **Supports.** A support is a face of `binom p 2 + r₀` sites. The first line has ranks `(a, b)`,
  the second `(b, a)`.
* **Labels.** A source of colour `t` at index `i` is marked when the longest chain of colour `t`
  with sources at least `i` is longer than the longest with sources greater than `i`. Reading the
  positions `2i + t` in increasing order, a marked position opens and every other position closes
  the most recent open one, if any. The pairs form the label.
* **Facets.** A facet is a pair of supports, one on each line, whose labels have no closed curve
  when the label of the second line is reflected onto the first line (`compatible`).

The positive line has the characters `X_i / Y_j` (colour 0) and `β Y_i / X_j` (colour 1) at the
universal nodes. The negative line, read in the reversed order, has the inverses of
`X_{j'} / (β Y_{i'})` and `Y_{j'} / X_{i'}` with `i' = p - 1 - i` and `j' = p - 1 - j`. These are
the characters of `check_facet_sum.py`.

`#eval` of `circularFacets` gives 2, 42 and 3 facets for `(a, b) = (0, 1)`, `(1, 1)` and
`(0, 2)`, as in the table of `mixed_hook_shells.md`, §4. The checks are recorded in
`shelling.md`.

There are two applications of the complex.

* For the active factor, `universalActiveExpansion_of_circular` uses
  `CircularFaceIdentity` and `CircularShelling`. The former also gives the shift bound
  of Lemma 2 of `mixed_hook_shells.md` by `shift_nonneg_of_circularFaceIdentity`.
* For the geometric coefficient, `HookRibbonNonnegativity` proves the scheme initial
  ideal statement and uses the Boolean partition directly. This argument does
  not assume `CircularFaceIdentity`.

In `HookRibbonIntervalPartitions`, `circularTour_shelling` proves the shelling and
identifies its restriction sets in every rank. Its inputs include connectivity over
each face and a local test on faces two sites short of a facet.

An account of the proof with a small example is in `notes/hook_family/circular_complex.md`.
-/

namespace SymFun.HookRibbon.Circular

open Finset

/-- A site of one line: a colour `t` (`false` for `X_i → Y_j`, `true` for `Y_i → X_j`), a source
`i` and a target `j` with `i + t ≤ j`. -/
def LSite (p : ℕ) := {s : Bool × Fin p × Fin p // s.2.1.val + s.1.toNat ≤ s.2.2.val}

variable {p : ℕ}

instance : DecidableEq (LSite p) :=
  inferInstanceAs (DecidableEq {s : Bool × Fin p × Fin p // s.2.1.val + s.1.toNat ≤ s.2.2.val})

instance : Fintype (LSite p) :=
  inferInstanceAs (Fintype {s : Bool × Fin p × Fin p // s.2.1.val + s.1.toNat ≤ s.2.2.val})

/-- The colour of a site. -/
abbrev LSite.col (x : LSite p) : Bool := x.1.1

/-- The source of a site. -/
abbrev LSite.src (x : LSite p) : Fin p := x.1.2.1

/-- The target of a site. -/
abbrev LSite.tgt (x : LSite p) : Fin p := x.1.2.2

/-! ### Faces of one line -/

/-- A chain of colour `t`: sites of colour `t` with distinct sources, in which a smaller source
has a smaller target. -/
def IsChain (t : Bool) (C : Finset (LSite p)) : Prop :=
  (∀ x ∈ C, x.col = t) ∧ (∀ x ∈ C, ∀ y ∈ C, x.src = y.src → x = y) ∧
    ∀ x ∈ C, ∀ y ∈ C, x.src < y.src → x.tgt < y.tgt

instance (t : Bool) (C : Finset (LSite p)) : Decidable (IsChain t C) := by
  unfold IsChain; infer_instance

/-- A chain `x` of colour `t` and a chain `y` of the other colour violate the interval bound when
`|x| + |y| + min(i, u + 1 - t) ≥ max(j, v) + 2`. Here `i`, `j` are the first and last sources of
`x`, `u` the first source and `v` the last target of `y`. The minimum and maximum are expressed
through all candidate values. -/
def Violates (t : Bool) (x y : Finset (LSite p)) : Prop :=
  ∀ l ∈ x.image (fun s => s.src.val) ∪ y.image (fun s => s.src.val + (if t then 0 else 1)),
    ∀ u ∈ x.image (fun s => s.src.val) ∪ y.image (fun s => s.tgt.val),
      u + 2 ≤ x.card + y.card + l

instance (t : Bool) (x y : Finset (LSite p)) : Decidable (Violates t x y) := by
  unfold Violates; infer_instance

/-- Two subsets of a face pass the interval test: unless `x` is a nonempty chain of colour `t`
and `y` a nonempty chain of the other colour, there is nothing to test; otherwise they do not
violate the bound. -/
def PairOK (t : Bool) (x y : Finset (LSite p)) : Prop :=
  IsChain t x → IsChain (!t) y → x.Nonempty → y.Nonempty → ¬ Violates t x y

instance (t : Bool) (x y : Finset (LSite p)) : Decidable (PairOK t x y) := by
  unfold PairOK; infer_instance

/-- **Faces of a line with ranks `r₀`, `r₁`.** No chain of colour `0` is longer than `r₀`, none of
colour `1` is longer than `r₁`, and no two nonempty chains of opposite colours violate the
interval bound. -/
def LineFace (r₀ r₁ : ℕ) (S : Finset (LSite p)) : Prop :=
  (∀ C ∈ S.powerset, IsChain false C → C.card ≤ r₀) ∧
    (∀ C ∈ S.powerset, IsChain true C → C.card ≤ r₁) ∧
      ∀ t : Bool, ∀ x ∈ S.powerset, ∀ y ∈ S.powerset, PairOK t x y

instance (r₀ r₁ : ℕ) (S : Finset (LSite p)) : Decidable (LineFace r₀ r₁ S) := by
  unfold LineFace; infer_instance

/-- The largest supports of a line with ranks `r₀`, `r₁`: its faces with `binom p 2 + r₀`
sites. -/
def supports (p r₀ r₁ : ℕ) : Finset (Finset (LSite p)) :=
  (univ.powersetCard (p.choose 2 + r₀)).filter (LineFace r₀ r₁)

/-! ### Labels -/

/-- The length of the longest chain of colour `t` in `S` with all sources at least `i`. -/
def chainLenFrom (S : Finset (LSite p)) (t : Bool) (i : ℕ) : ℕ :=
  (((S.filter fun s => s.col = t ∧ i ≤ s.src.val).powerset).filter (IsChain t)).sup card

/-- The marked positions `2i + t`: the longest chain of colour `t` grows when the sources at
index `i` are allowed. -/
def marked (S : Finset (LSite p)) : Finset ℕ :=
  ((univ : Finset (Bool × Fin p)).filter fun ti =>
      chainLenFrom S ti.1 (ti.2.val + 1) < chainLenFrom S ti.1 ti.2.val).image
    fun ti => 2 * ti.2.val + ti.1.toNat

/-- The stack matching of positions `0, …, n-1`: a marked position is pushed, and every other
position is paired with the most recent unpaired marked position, if any. -/
def stackMatch (isMarked : ℕ → Bool) (n : ℕ) : List ℕ × List (ℕ × ℕ) :=
  (List.range n).foldl
    (fun st x =>
      if isMarked x then (x :: st.1, st.2)
      else match st.1 with
        | [] => st
        | y :: ys => (ys, (y, x) :: st.2))
    ([], [])

/-- The label of a support: the pairs of its stack matching on the `2p` positions. -/
def label (S : Finset (LSite p)) : List (ℕ × ℕ) :=
  (stackMatch (fun x => decide (x ∈ marked S)) (2 * p)).2

/-- A list of edges on the vertices `0, …, n-1` has no closed curve, a repeated edge included:
merging the components of the endpoints of each edge in turn never meets an edge whose endpoints
already lie in one component. -/
def acyclic (edges : List (ℕ × ℕ)) : Bool :=
  (edges.foldl
    (fun (st : Option (ℕ → ℕ)) e => st.bind fun comp =>
      if comp e.1 = comp e.2 then none
      else some fun z => if comp z = comp e.2 then comp e.1 else comp z)
    (some id)).isSome

/-- Two labels are compatible when the label of the first line and the reflection
`x ↦ 2p - 1 - x` of the label of the second line together have no closed curve. -/
def compatible (p : ℕ) (left right : List (ℕ × ℕ)) : Bool :=
  acyclic (left ++ right.map fun e => (2 * p - 1 - e.2, 2 * p - 1 - e.1))

/-! ### The complex -/

/-- The sites of the complex: the positive line (`inl`) and the negative line (`inr`). -/
abbrev Site (p : ℕ) := LSite p ⊕ LSite p

/-- **The facets of `Δ_{a,b}`**: pairs of largest supports, of ranks `(a, b)` on the positive
line and `(b, a)` on the negative line, with compatible labels. -/
def circularFacets (a b : ℕ) : Finset (Finset (Site (a + b + 1))) :=
  (((supports (a + b + 1) a b) ×ˢ (supports (a + b + 1) b a)).filter fun LR =>
      compatible (a + b + 1) (label LR.1) (label LR.2)).image fun LR => LR.1.disjSum LR.2

/-- The faces of `Δ_{a,b}`: all subsets of its facets. -/
def circularFaces (a b : ℕ) : Finset (Finset (Site (a + b + 1))) :=
  (circularFacets a b).biUnion powerset

/-! ### Counting sites -/

/-- The sites of one line correspond to the `p²` pairs `(r, c)`: colour `1` with `r < c` and
colour `0` with `c ≤ r`. -/
def lsiteEquiv : LSite p ≃ Fin p × Fin p :=
  show {s : Bool × Fin p × Fin p // s.2.1.val + s.1.toNat ≤ s.2.2.val} ≃ Fin p × Fin p from
  { toFun := fun x => if x.1.1 then (x.1.2.1, x.1.2.2) else (x.1.2.2, x.1.2.1)
    invFun := fun rc => if h : rc.1 < rc.2 then ⟨(true, rc.1, rc.2), by simpa using h⟩
      else ⟨(false, rc.2, rc.1), by simpa using not_lt.mp h⟩
    left_inv := by
      rintro ⟨⟨t, i, j⟩, h⟩
      cases t
      · have hij : i ≤ j := by simpa using h
        simp [not_lt.mpr hij]
      · have hij : i < j := Fin.lt_def.mpr (by simp at h; omega)
        simp [hij]
    right_inv := by
      rintro ⟨r, c⟩
      by_cases h : r < c
      · simp [h]
      · simp [h] }

theorem card_lsite : Fintype.card (LSite p) = p * p := by
  rw [Fintype.card_congr lsiteEquiv, Fintype.card_prod, Fintype.card_fin]

theorem card_site : Fintype.card (Site p) = 2 * (p * p) := by
  rw [Fintype.card_sum, card_lsite, two_mul]

theorem mem_supports {r₀ r₁ : ℕ} {S : Finset (LSite p)} :
    S ∈ supports p r₀ r₁ ↔ S.card = p.choose 2 + r₀ ∧ LineFace r₀ r₁ S := by
  simp [supports, mem_powersetCard]

theorem exists_of_mem_circularFacets {a b : ℕ} {F : Finset (Site (a + b + 1))}
    (hF : F ∈ circularFacets a b) :
    ∃ (L R : Finset (LSite (a + b + 1))), L.card = (a + b + 1).choose 2 + a ∧
      R.card = (a + b + 1).choose 2 + b ∧ F = L.disjSum R := by
  obtain ⟨⟨L, R⟩, hLR, rfl⟩ := mem_image.mp hF
  obtain ⟨hmem, -⟩ := mem_filter.mp hLR
  obtain ⟨hL, hR⟩ := mem_product.mp hmem
  exact ⟨L, R, (mem_supports.mp hL).1, (mem_supports.mp hR).1, rfl⟩

/-! ### Characters and hypotheses of the active factor expansion -/

noncomputable section

open Finsupp (single)

/-- The sign of a site: positive on the first line, negative on the second. -/
def sitePos : Site p → Bool
  | .inl _ => true
  | .inr _ => false

@[simp] theorem sitePos_inl (x : LSite p) : sitePos (Sum.inl x) = true := rfl

@[simp] theorem sitePos_inr (x : LSite p) : sitePos (Sum.inr x) = false := rfl

/-- The monomial `v_e` of a site at the universal nodes. On the positive line it is `X_i / Y_j`
(colour 0) or `β Y_i / X_j` (colour 1). On the negative line, with `i' = p - 1 - i` and
`j' = p - 1 - j`, it is `X_{j'} / (β Y_{i'})` or `Y_{j'} / X_{i'}`, and the character of the site
is its inverse. -/
def siteExp : Site p → HookVar p →₀ ℕ
  | .inl x => if x.col then betaYXExp x.src x.tgt else upExp x.src x.tgt
  | .inr x => if x.col then downExp (p - 1 - x.src) (p - 1 - x.tgt)
      else xBetaYExp (p - 1 - x.tgt) (p - 1 - x.src)

/-- Every site monomial involves `q` or `t`. -/
theorem siteExp_ne (e : Site p) : siteExp e HookVar.q ≠ 0 ∨ siteExp e HookVar.t ≠ 0 := by
  rcases e with x | x
  · by_cases h : x.col
    · left; simp [siteExp, h, betaYXExp]
    · left; simpa [siteExp, h] using upExp_q (p := p) x.src x.tgt
  · by_cases h : x.col
    · right; simpa [siteExp, h] using downExp_t (p := p) (p - 1 - x.src) (p - 1 - x.tgt)
    · right; simp [siteExp, h, xBetaYExp]

/-- The Laurent exponent of the residual unit
`U_0 = β^{binom (b+1) 2 - binom (p+1) 2} c_0⁻¹ d_0^{a+1}` of `mixed_hook_shells.md`, (2), with
`M_{ij} = X_j / Y_i`, `d_0 = ∏_i M_{ii}` and `c_0 = ∏_{i<j} M_{ij}`. -/
def unitShift (a b : ℕ) : HookVar (a + b + 1) → ℤ :=
  (((b + 1).choose 2 : ℤ) - ((a + b + 2).choose 2 : ℤ)) •
      (Shelling.zexp (single HookVar.q 1) - Shelling.zexp (single HookVar.t 1)) -
    ∑ ij ∈ (univ : Finset (Fin (a + b + 1) × Fin (a + b + 1))).filter (fun ij => ij.1 < ij.2),
      (Shelling.zexp (xExp ij.2) - Shelling.zexp (yExp ij.1)) +
    ((a + 1 : ℕ) : ℤ) • ∑ i : Fin (a + b + 1), (Shelling.zexp (xExp i) - Shelling.zexp (yExp i))

/-- The sign exponent `p² + 1 + binom (p+1) 2 - a` of the face identity. -/
def signExp (a b : ℕ) : ℕ := (a + b + 1) ^ 2 + 1 + ((a + b + 2).choose 2 - a)

/-- **The face identity for `Δ_{a,b}`.** At every admissible choice of values the active factor
of rank `a` at the universal nodes is `(-1)^{signExp} g^{U_0}` times the face sum of the circular
complex, with the characters `v_e` on the positive line and `v_e⁻¹` on the negative line.

This is (2) of `mixed_hook_shells.md` at `6a9e64d` combined with its face sum: the character
identity `bdd_hook_circular.md`, Theorem 2, (4), at `52e4bc7`, expresses the active factor through
the K-polynomial of `Z_{a,b}`, and the squarefree initial ideal of `bdd_circular_chains.md`,
Theorem 2, and `bdd_circular_facets.md`, Theorem 2, has `Δ_{a,b}` as its complex. These are
unpublished written proofs. The identity is checked numerically for
`(p, a) = (3,1), (4,1), (4,2), (5,1), (5,2), (6,2), (6,3)` by `check_facet_sum.py` (unpublished).
It is not proved in Lean for general ranks and is a hypothesis of the active factor argument.
The proof for every hook input in `HookRibbonPhysical` does not use it. -/
def CircularFaceIdentity (a b : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (g : HookVar (a + b + 1) → K), Admissible g →
    activeFactor (a + b + 1) a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
      (-1) ^ signExp a b * zmono g (unitShift a b) *
        ∑ S ∈ circularFaces a b, Shelling.faceTerm (Shelling.signedChar sitePos siteExp g) S

/-- **A shelling of `Δ_{a,b}`**: an order of its facets in which the restriction set of each
facet lies in no earlier facet. The written proof of `mixed_hook_tours.md`, Theorem 8, at
`6a9e64d` constructs one for all ranks by following paths through both triangular arrays.
`check_mixed_hook_shells.py` there constructs one for `p ≤ 6`. The theorem
`circularShelling_holds` in `HookRibbonIntervalPartitions` proves it in all ranks. Here
`circularShelling_of_local` gives the reduction to `CircularConnected` and
`CircularLocalSinks`. -/
def CircularShelling (a b : ℕ) : Prop :=
  ∃ (n : ℕ) (F : Fin n → Finset (Site (a + b + 1))),
    univ.image F = circularFacets a b ∧ Shelling.IsShelling F

/-- The faces of the complex of an order of the facets of `Δ_{a,b}` are the faces of
`Δ_{a,b}`. -/
theorem faces_eq_circularFaces {a b n : ℕ} {F : Fin n → Finset (Site (a + b + 1))}
    (hF : univ.image F = circularFacets a b) : Shelling.faces F = circularFaces a b := by
  rw [circularFaces, ← hF, Finset.image_biUnion]
  rfl

/-- `2 binom p 2 + p = p²`. -/
theorem two_mul_choose_two_add (p : ℕ) : 2 * p.choose 2 + p = p * p := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd]
  cases p with
  | zero => rfl
  | succ n => simp; ring

/-- `p² + 1` sites lie outside each facet, and `p² - binom p 2 - b` of them are negative. -/
theorem card_outside {a b : ℕ} {F : Finset (Site (a + b + 1))} (hF : F ∈ circularFacets a b) :
    (univ \ F).card = (a + b + 1) ^ 2 + 1 ∧
      Shelling.negOutside sitePos F = (a + b + 1) * (a + b + 1) - ((a + b + 1).choose 2 + b) := by
  obtain ⟨L, R, hL, hR, rfl⟩ := exists_of_mem_circularFacets hF
  have hH := two_mul_choose_two_add (a + b + 1)
  refine ⟨?_, ?_⟩
  · rw [card_univ_sdiff, card_site, card_disjSum, hL, hR, sq]
    omega
  · have hfilt : (univ \ L.disjSum R).filter (fun e => sitePos e = false) =
        (univ \ R).map Function.Embedding.inr := by
      ext x
      rcases x with x | x <;> simp [Finset.mem_disjSum]
    rw [Shelling.negOutside, hfilt, card_map, card_univ_sdiff, card_lsite, hR]

/-- Every facet of `Δ_{a,b}` has `p² - 1` sites. -/
theorem card_facet {a b : ℕ} {F : Finset (Site (a + b + 1))} (hF : F ∈ circularFacets a b) :
    F.card = (a + b + 1) ^ 2 - 1 := by
  have h := (card_outside hF).1
  rw [card_univ_sdiff, card_site] at h
  have hle : F.card ≤ 2 * ((a + b + 1) * (a + b + 1)) := by
    have := card_le_univ F
    rwa [card_site] at this
  rw [sq] at h ⊢
  omega

/-- The sign exponent plus the number of negative sites outside a facet is even. -/
theorem even_signExp_add_negOutside {a b : ℕ} {F : Finset (Site (a + b + 1))}
    (hF : F ∈ circularFacets a b) : Even (signExp a b + Shelling.negOutside sitePos F) := by
  rw [(card_outside hF).2, signExp]
  have hH := two_mul_choose_two_add (a + b + 1)
  have hL : (a + b + 2).choose 2 = (a + b + 1).choose 2 + (a + b + 1) := by
    rw [show a + b + 2 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
      add_comm]
  rw [hL, sq]
  refine ⟨(a + b + 1) * (a + b + 1) + 1, ?_⟩
  generalize (a + b + 1) * (a + b + 1) = P at *
  generalize (a + b + 1).choose 2 = H at *
  omega

/-- **The shifts are ordinary.** For every shelling of `Δ_{a,b}`, the face identity makes each
shift `U_0 + shift(R_k, F_k)` nonnegative (`Shelling.shift_nonneg_of_faceIdentity`). -/
theorem shift_nonneg_of_circularFaceIdentity {a b : ℕ} (hid : CircularFaceIdentity a b)
    {n : ℕ} {F : Fin n → Finset (Site (a + b + 1))} (hF : univ.image F = circularFacets a b)
    (hshell : Shelling.IsShelling F) (k : Fin n) (w : HookVar (a + b + 1)) :
    0 ≤ (unitShift a b + Shelling.shift sitePos siteExp (Shelling.restriction F k) (F k)) w := by
  have hmem : ∀ k, F k ∈ circularFacets a b := fun k => hF ▸ mem_image_of_mem F (mem_univ k)
  refine Shelling.shift_nonneg_of_faceIdentity (show a ≤ a + b + 1 by omega) sitePos siteExp
    siteExp_ne F hshell (signExp a b) (unitShift a b) (fun k => even_signExp_add_negOutside (hmem k)) ?_ k w
  intro K _ g hA
  rw [hid K g hA, faces_eq_circularFaces hF]

/-- **The expansion from the circular complex.** The face identity and a shelling of `Δ_{a,b}`
give the equivariant expansion of the active factor of rank `a` with `p = a + b + 1`
components. The reduction is ours. Use `circularShelling_holds` for the shelling input. -/
theorem universalActiveExpansion_of_circular {a b : ℕ} (hid : CircularFaceIdentity a b)
    (hsh : CircularShelling a b) : UniversalActiveExpansion (a + b + 1) a := by
  obtain ⟨n, F, hF, hshell⟩ := hsh
  have hmem : ∀ k, F k ∈ circularFacets a b := fun k => hF ▸ mem_image_of_mem F (mem_univ k)
  refine Shelling.universalActiveExpansion_of_shelling sitePos siteExp siteExp_ne F hshell
    (fun k => (card_outside (hmem k)).1) (signExp a b) (unitShift a b)
    (fun k => even_signExp_add_negOutside (hmem k))
    (shift_nonneg_of_circularFaceIdentity hid hF hshell) ?_
  intro K _ g hA
  rw [hid K g hA, faces_eq_circularFaces hF]

/-! ### The shelling from the local criterion -/

/-- Two facets of `Δ_{a,b}` are **adjacent over** a set `S` of sites if they are distinct, both
contain `S` and share a ridge. -/
def FacetAdj (a b : ℕ) (S F G : Finset (Site (a + b + 1))) : Prop :=
  F ∈ circularFacets a b ∧ G ∈ circularFacets a b ∧ F ≠ G ∧ S ⊆ F ∧ S ⊆ G ∧
    (F ∩ G).card + 1 = G.card

/-- **Connectivity of `Δ_{a,b}` over every face.** Any two facets containing a set `S` of sites
are joined by a chain of facets containing `S`, consecutive ones sharing a ridge. This is the
connectivity by exchanges over every face of `bdd_circular_positroids.md`, §6, proof of
Theorem 1, at `52e4bc7`, with the reductions of `bdd_circular_subwords.md`, §6. The unpublished
written proof uses positroid varieties over `ℂ`. The Lean proof `circularConnected_holds` in
`HookRibbonCommonConnectivity` uses common complements and exchanges of labels. -/
def CircularConnected (a b : ℕ) : Prop :=
  ∀ S F G : Finset (Site (a + b + 1)), F ∈ circularFacets a b → G ∈ circularFacets a b →
    S ⊆ F → S ⊆ G → Relation.ReflTransGen (FacetAdj a b S) F G

/-- **One sink at the faces two sites short of a facet.** An order of the facets of `Δ_{a,b}` in
which every set of `p² - 3` sites is a sink over at most one facet: at most one facet contains
it and has its restriction set inside it. For the order of `mixed_hook_tours.md`, §3, at
`6a9e64d` (by GPT Astra 6.3, unpublished), this is Corollary 4 when the link of the face is a
path and Theorem 7 when it is a cycle. See `circularLocalSinks_of_tours` in
`HookRibbonToursShelling` for the reduction to the local sign tests. -/
def CircularLocalSinks (a b : ℕ) : Prop :=
  ∃ (n : ℕ) (F : Fin n → Finset (Site (a + b + 1))),
    univ.image F = circularFacets a b ∧ Function.Injective F ∧
      ∀ T : Finset (Site (a + b + 1)), T.card + 2 = (a + b + 1) ^ 2 - 1 →
        ∀ j k, Shelling.IsSinkOver F T j → Shelling.IsSinkOver F T k → j = k

/-- **The shelling from the local criterion** (`mixed_hook_choices.md`, §2, at `68c2f28`).
Connectivity over every face and one sink at the faces two sites short of a facet give a
shelling of `Δ_{a,b}` (`Shelling.isShelling_of_local`). -/
theorem circularShelling_of_local {a b : ℕ} (hc : CircularConnected a b)
    (hl : CircularLocalSinks a b) : CircularShelling a b := by
  obtain ⟨n, F, hF, hinj, hloc⟩ := hl
  have hmem : ∀ k, F k ∈ circularFacets a b := fun k => hF ▸ mem_image_of_mem F (mem_univ k)
  have hsurj : ∀ G ∈ circularFacets a b, ∃ i, F i = G := fun G hG => by
    rw [← hF] at hG
    simpa using hG
  refine ⟨n, F, hF, Shelling.isShelling_of_local (fun k => card_facet (hmem k)) ?_ hloc⟩
  intro S j k hSj hSk
  have key : ∀ G, Relation.ReflTransGen (FacetAdj a b S) (F j) G → ∀ i, F i = G →
      Relation.ReflTransGen (Shelling.AdjOver F S) j i := by
    intro G hG
    induction hG with
    | refl =>
      intro i hi
      obtain rfl := hinj hi
      exact .refl
    | @tail G G' _ hadj ih =>
      intro i hi
      obtain ⟨hG, -, hne, hSG, hSG', hcard⟩ := hadj
      obtain ⟨i₀, hi₀⟩ := hsurj G hG
      refine (ih i₀ hi₀).tail ⟨fun h => hne (by rw [← hi₀, ← hi, h]), ?_, ?_, ?_⟩
      · rw [hi₀]
        exact hSG
      · rw [hi]
        exact hSG'
      · rw [hi₀, hi]
        exact hcard
  exact key (F k) (hc S (F j) (F k) (hmem j) (hmem k) hSj hSk) k rfl

/-- The face identity and a shelling of `Δ_{a,b}` together imply the expansion of
the active factor. The shelling is proved in `HookRibbonIntervalPartitions`. -/
def CircularInputs (a b : ℕ) : Prop :=
  CircularFaceIdentity a b ∧ CircularShelling a b

/-- The two inputs give the equivariant expansion of rank `a`. -/
theorem CircularInputs.universalActiveExpansion {a b : ℕ} (h : CircularInputs a b) :
    UniversalActiveExpansion (a + b + 1) a :=
  universalActiveExpansion_of_circular h.1 h.2

end

end SymFun.HookRibbon.Circular
