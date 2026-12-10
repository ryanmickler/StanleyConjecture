import StanleyConj.MacEvalOp

/-!
# `D_n^1` and `D_n^r` commute on symmetric polynomials

Proves `MacPieri.macD_one_comm`: `D_n^1 D_n^r f = D_n^r D_n^1 f` for symmetric `f`. The book obtains
the commutation of the `D_n^r` from VI (4.15), and VI (4.15) from the kernel identity VI (3.12) for
every `r`. The library has the kernel identity for `r = 1` only, so the commutation with `D_n^1`
is proved here directly, and VI (4.15) for every `r` is derived from it in `MacEigenAll.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (3.12),
p. 317, VI (4.15), p. 324, VI (6.1), (6.2), p. 331. The proof below is not in the book.

Here `T_{u,I} x` is `x` with the coordinates in `I` multiplied by `u` (`scl u I x`). With
`A_I(x) = a_δ(T_{t,I}x)/a_δ(x)` and VI (6.2) at the points `u_β` (`eval_uPt_macD`), both
sides at `u_β` are sums over pairs `(i, I)`, `|I| = r`, of a coefficient times
`f(u_{β+ε_i+ε_I})`.
* For `i ∈ I` the two coefficients are equal (`Aprod_comm_mem`).
* For `i ∉ I` put `J = I ∪ {i}`. The sums over `i ∈ J` of the two coefficients are equal
  (`sum_Aprod_comm`). After removing the common factor `Π_{k ∈ J, j ∉ J} c(x_k, x_j)`,
  `c(a, b) = (t a - b)/(a - b)`, this is
  `Σ_{i ∈ J} Π_{k ∈ J - i} c(x_i, x_k) c(x_k, q x_i) = Σ_{i ∈ J} Π_{k ∈ J - i} c(x_k, x_i) c(x_i, q x_k)`
  (`sum_prod_cc_symm`), which is `kernelSum_symm` (the case `r = 1` of the symmetry behind
  VI (3.12)) for the variables `x_k`, `k ∈ J`, and `y_k = q / (t x_k)`.
The points `u_β` are Zariski dense (`PairForm.poly_eq_zero_of_eval_zero_on_D`).
-/

open Finset MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacPieri

variable {n : ℕ}

theorem cc_mul_left {q : QQt} (hq : q ≠ 0) (a b : QQt) : cc (q * a) (q * b) = cc a b := by
  unfold cc
  rw [← mul_assoc, mul_comm macT q, mul_assoc, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hq]

/-! ### Sets -/

theorem compl_singleton_eq {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) :
    ({i} : Finset (Fin n))ᶜ = J.erase i ∪ Jᶜ := by
  ext j
  simp only [mem_compl, mem_singleton, mem_union, mem_erase]
  constructor
  · intro hne
    by_cases hj : j ∈ J
    · exact Or.inl ⟨hne, hj⟩
    · exact Or.inr hj
  · rintro (⟨hne, _⟩ | hj)
    · exact hne
    · rintro rfl; exact hj hi

theorem disjoint_erase_compl (J : Finset (Fin n)) (i : Fin n) : Disjoint (J.erase i) Jᶜ := by
  rw [disjoint_left]
  intro j hj hj'
  exact (mem_compl.1 hj') (mem_erase.1 hj).2

theorem compl_erase_eq {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) :
    (J.erase i)ᶜ = insert i Jᶜ := by
  ext j
  simp only [mem_compl, mem_erase, mem_insert, not_and]
  constructor
  · intro h
    by_cases hj : j = i
    · exact Or.inl hj
    · exact Or.inr (h hj)
  · rintro (rfl | hj) hne
    · exact absurd rfl hne
    · exact hj

/-- For `i ∈ J`, `A_{{i}}(y) = Π_{k ∈ J - i} c(y_i, y_k) · Π_{j ∉ J} c(y_i, y_j)`, where
`A_I(y) = Π_{k ∈ I, j ∉ I} c(y_k, y_j)` (`Aprod`) and `c(a, b) = (t a - b)/(a - b)` (`cc`). -/
theorem Aprod_singleton {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (y : Fin n → QQt) :
    Aprod {i} y = (∏ k ∈ J.erase i, cc (y i) (y k)) * ∏ j ∈ Jᶜ, cc (y i) (y j) := by
  rw [Aprod, prod_singleton, compl_singleton_eq hi, prod_union (disjoint_erase_compl J i)]

/-- For `i ∈ J`, `A_{J - i}(y) = Π_{k ∈ J - i} (c(y_k, y_i) · Π_{j ∉ J} c(y_k, y_j))`. -/
theorem Aprod_erase {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (y : Fin n → QQt) :
    Aprod (J.erase i) y =
      ∏ k ∈ J.erase i, (cc (y k) (y i) * ∏ j ∈ Jᶜ, cc (y k) (y j)) := by
  rw [Aprod, compl_erase_eq hi]
  refine prod_congr rfl fun k _ => ?_
  rw [prod_insert (by simp [hi])]

/-- The case `i ∈ I`: `A_i(x) A_I(T_{q,i} x) = A_I(x) A_i(T_{q,I} x)`. -/
theorem Aprod_comm_mem {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) (x : Fin n → QQt) :
    Aprod {i} x * Aprod I (scl macQ {i} x) = Aprod I x * Aprod {i} (scl macQ I x) := by
  have hq := macQ_ne_zero
  rw [Aprod_singleton hi x, Aprod_singleton hi (scl macQ I x)]
  have e1 : ∀ y : Fin n → QQt, Aprod I y =
      (∏ j ∈ Iᶜ, cc (y i) (y j)) * ∏ k ∈ I.erase i, ∏ j ∈ Iᶜ, cc (y k) (y j) := fun y => by
    rw [Aprod]
    exact (mul_prod_erase I (fun k => ∏ j ∈ Iᶜ, cc (y k) (y j)) hi).symm
  rw [e1 x, e1 (scl macQ {i} x)]
  have a1 : ∀ j ∈ Iᶜ, cc (scl macQ {i} x i) (scl macQ {i} x j) = cc (macQ * x i) (x j) := by
    intro j hj
    have hji : j ≠ i := fun h => (mem_compl.1 hj) (h ▸ hi)
    simp [scl, hji]
  have a2 : ∀ k ∈ I.erase i, ∏ j ∈ Iᶜ, cc (scl macQ {i} x k) (scl macQ {i} x j) =
      ∏ j ∈ Iᶜ, cc (x k) (x j) := by
    intro k hk
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => (mem_compl.1 hj) (h ▸ hi)
    simp [scl, hji, (mem_erase.1 hk).1]
  have a3 : ∀ k ∈ I.erase i, cc (scl macQ I x i) (scl macQ I x k) = cc (x i) (x k) := by
    intro k hk
    simp only [scl, hi, (mem_erase.1 hk).2, if_true]
    exact cc_mul_left hq _ _
  have a4 : ∀ j ∈ Iᶜ, cc (scl macQ I x i) (scl macQ I x j) = cc (macQ * x i) (x j) := by
    intro j hj
    simp [scl, hi, mem_compl.1 hj]
  rw [prod_congr rfl a1, prod_congr rfl a2, prod_congr rfl a3, prod_congr rfl a4]
  ring

/-- The common factor in the case `i ∉ I`, `J = I ∪ {i}`, for the coefficient of
`D_n^1 D_n^r f`: for `i ∈ J`,
`A_{{i}}(x) A_{J - i}(T_{q,i} x) = A_J(x) Π_{k ∈ J - i} c(x_i, x_k) c(x_k, q x_i)`. -/
theorem Aprod_mul_erase_left {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (x : Fin n → QQt) :
    Aprod {i} x * Aprod (J.erase i) (scl macQ {i} x) =
      Aprod J x * ∏ k ∈ J.erase i, cc (x i) (x k) * cc (x k) (macQ * x i) := by
  rw [Aprod_singleton hi x, Aprod_erase hi]
  have a1 : ∀ k ∈ J.erase i, cc (scl macQ {i} x k) (scl macQ {i} x i) *
      ∏ j ∈ Jᶜ, cc (scl macQ {i} x k) (scl macQ {i} x j) =
      cc (x k) (macQ * x i) * ∏ j ∈ Jᶜ, cc (x k) (x j) := by
    intro k hk
    have hki := (mem_erase.1 hk).1
    congr 1
    · simp [scl, hki]
    · refine prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => (mem_compl.1 hj) (h ▸ hi)
      simp [scl, hki, hji]
  rw [prod_congr rfl a1, prod_mul_distrib, prod_mul_distrib, Aprod,
    ← mul_prod_erase J (fun k => ∏ j ∈ Jᶜ, cc (x k) (x j)) hi]
  ring

/-- The common factor in the case `i ∉ I`, `J = I ∪ {i}`, for the coefficient of
`D_n^r D_n^1 f`: for `i ∈ J`,
`A_{J - i}(x) A_{{i}}(T_{q,J-i} x) = A_J(x) Π_{k ∈ J - i} c(x_k, x_i) c(x_i, q x_k)`. -/
theorem Aprod_mul_erase_right {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (x : Fin n → QQt) :
    Aprod (J.erase i) x * Aprod {i} (scl macQ (J.erase i) x) =
      Aprod J x * ∏ k ∈ J.erase i, cc (x k) (x i) * cc (x i) (macQ * x k) := by
  rw [Aprod_singleton hi (scl macQ (J.erase i) x), Aprod_erase hi]
  have a1 : ∀ k ∈ J.erase i, cc (scl macQ (J.erase i) x i) (scl macQ (J.erase i) x k) =
      cc (x i) (macQ * x k) := by
    intro k hk
    simp [scl, hk]
  have a2 : ∀ j ∈ Jᶜ, cc (scl macQ (J.erase i) x i) (scl macQ (J.erase i) x j) =
      cc (x i) (x j) := by
    intro j hj
    have : j ∉ J.erase i := fun h => (mem_compl.1 hj) (mem_erase.1 h).2
    simp [scl, this]
  rw [prod_congr rfl a1, prod_congr rfl a2, prod_mul_distrib, prod_mul_distrib, Aprod,
    ← mul_prod_erase J (fun k => ∏ j ∈ Jᶜ, cc (x k) (x j)) hi]
  ring

/-! ### The identity from `kernelSum_symm` -/

/-- Reindexing by a bijection `e : Fin m ≃ J`:
`Σ_{a} Π_{b ≠ a} g(e a, e b) = Σ_{i ∈ J} Π_{k ∈ J - i} g(i, k)`. -/
theorem sum_prod_equiv {J : Finset (Fin n)} {m : ℕ} (e : Fin m ≃ {a // a ∈ J})
    (g : Fin n → Fin n → QQt) :
    ∑ a : Fin m, ∏ b ∈ univ.erase a, g (e a) (e b) = ∑ i ∈ J, ∏ k ∈ J.erase i, g i k := by
  classical
  rw [← Finset.sum_coe_sort J (fun i => ∏ k ∈ J.erase i, g i k), ← e.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  have hmap : J.erase (e a : Fin n) =
      (univ.erase a).map (e.toEmbedding.trans (Function.Embedding.subtype _)) := by
    ext k
    simp only [mem_erase, mem_map, mem_univ, and_true, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hne, hk⟩
      refine ⟨e.symm ⟨k, hk⟩, ?_, by simp⟩
      intro h
      apply hne
      rw [← h]
      simp
    · rintro ⟨b, hb, rfl⟩
      exact ⟨fun h => hb (e.injective (Subtype.ext h)), (e b).2⟩
  rw [hmap, prod_map]
  rfl

/-- `Σ_{i ∈ J} Π_{k ∈ J - i} c(x_i, x_k) c(x_k, q x_i) = Σ_{i ∈ J} Π_{k ∈ J - i} c(x_k, x_i)
c(x_i, q x_k)`, from `kernelSum_symm` with `y_k = q / (t x_k)`. -/
theorem sum_prod_cc_symm (J : Finset (Fin n)) {x : Fin n → QQt} (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hqx : ∀ i j, macQ * x i ≠ x j) :
    ∑ i ∈ J, ∏ k ∈ J.erase i, cc (x i) (x k) * cc (x k) (macQ * x i) =
      ∑ i ∈ J, ∏ k ∈ J.erase i, cc (x k) (x i) * cc (x i) (macQ * x k) := by
  classical
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  set m := J.card with hm
  set e : Fin m ≃ {a // a ∈ J} := J.equivFin.symm with he
  set x' : Fin m → QQt := fun a => x (e a) with hx'
  set y' : Fin m → QQt := fun a => macQ / (macT * x' a) with hy'
  have hx'inj : Function.Injective x' := fun a b h =>
    e.injective (Subtype.ext (hx h))
  have hx'0 : ∀ a, x' a ≠ 0 := fun a => hx0 _
  have hy'0 : ∀ a, y' a ≠ 0 := fun a => div_ne_zero hq (mul_ne_zero ht (hx'0 a))
  have hy'inj : Function.Injective y' := by
    intro a b h
    apply hx'inj
    simp only [hy'] at h
    rw [div_eq_div_iff (mul_ne_zero ht (hx'0 a)) (mul_ne_zero ht (hx'0 b))] at h
    have h2 : macQ * macT * (x' b - x' a) = 0 := by linear_combination h
    have := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hq ht)
    exact (sub_eq_zero.1 this).symm
  have hxy : ∀ a b, 1 - macT * x' a * y' b ≠ 0 := by
    intro a b
    simp only [hy']
    have h1 := hx'0 b
    have h2 : x' b - macQ * x' a ≠ 0 := sub_ne_zero.2 (hqx _ _).symm
    have e1 : 1 - macT * x' a * (macQ / (macT * x' b)) = (x' b - macQ * x' a) / x' b := by
      field_simp
    rw [e1]
    exact div_ne_zero h2 h1
  have hsymm := kernelSum_symm ht hx'inj hy'inj hx'0 hy'0 hxy
  set κ : QQt := (1 - macQ / macT) / (1 - macQ) with hκ
  have hκ0 : κ ≠ 0 := by
    have h1 : (1 - macQ : QQt) ≠ 0 := by
      have := one_sub_macQ_zpow_mul_macT_pow_ne_zero (A := 1) (n := 0) (Or.inl one_ne_zero)
      simpa using this
    have h2 : (macT - macQ : QQt) ≠ 0 := by
      intro h
      have h3 := qt_zpow_ne_one (A := 1) (B := -1) (Or.inl one_ne_zero)
      apply h3
      rw [zpow_one, zpow_neg_one, ← div_eq_mul_inv, div_eq_one_iff_eq ht]
      linear_combination -h
    rw [hκ]
    refine div_ne_zero ?_ h1
    rw [one_sub_div ht]
    exact div_ne_zero h2 ht
  -- the two kernel sums
  have hL : kernelSum macT x' y' = κ * ∑ a : Fin m, ∏ b ∈ univ.erase a,
      (fun i k => cc (x i) (x k) * (cc (x k) (macQ * x i) / macT)) (e a) (e b) := by
    unfold kernelSum
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_prod_erase univ (fun b => (1 - x' a * y' b) / (1 - macT * x' a * y' b))
      (mem_univ a), kernelCoeff, prod_mul_distrib]
    have e1 : (1 - x' a * y' a) / (1 - macT * x' a * y' a) = κ := by
      simp only [hy', hκ]
      have := hx'0 a
      congr 1 <;> first | (field_simp; ring) | field_simp
    have e2 : ∀ b ∈ univ.erase a, (1 - x' a * y' b) / (1 - macT * x' a * y' b) =
        cc (x' b) (macQ * x' a) / macT := by
      intro b _
      simp only [hy', cc]
      have h1 := hx'0 b
      have h2 : x' b - macQ * x' a ≠ 0 := sub_ne_zero.2 (hqx _ _).symm
      have h3 : 1 - macT * x' a * (macQ / (macT * x' b)) ≠ 0 := hxy a b
      rw [div_div, div_eq_div_iff h3 (mul_ne_zero h2 ht)]
      field_simp
    rw [e1, prod_congr rfl e2]
    simp only [hx', cc]
    ring
  have hR : kernelSum macT y' x' = κ * ∑ a : Fin m, ∏ b ∈ univ.erase a,
      (fun i k => cc (x k) (x i) * (cc (x i) (macQ * x k) / macT)) (e a) (e b) := by
    unfold kernelSum
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_prod_erase univ (fun b => (1 - y' a * x' b) / (1 - macT * y' a * x' b))
      (mem_univ a), kernelCoeff, prod_mul_distrib]
    have e1 : (1 - y' a * x' a) / (1 - macT * y' a * x' a) = κ := by
      simp only [hy', hκ]
      have := hx'0 a
      congr 1 <;> first | (field_simp; ring) | field_simp
    have e2 : ∀ b ∈ univ.erase a, (1 - y' a * x' b) / (1 - macT * y' a * x' b) =
        cc (x' a) (macQ * x' b) / macT := by
      intro b _
      simp only [hy', cc]
      have h1 := hx'0 a
      have h2 : x' a - macQ * x' b ≠ 0 := sub_ne_zero.2 (hqx _ _).symm
      have n1 : 1 - macQ / (macT * x' a) * x' b =
          (macT * x' a - macQ * x' b) / (macT * x' a) := by
        rw [eq_div_iff (mul_ne_zero ht h1), sub_mul, one_mul, div_mul_eq_mul_div,
          div_mul_cancel₀ _ (mul_ne_zero ht h1)]
      have n2 : 1 - macT * (macQ / (macT * x' a)) * x' b = (x' a - macQ * x' b) / x' a := by
        have k : macT * (macQ / (macT * x' a)) = macQ / x' a := by
          rw [mul_div_assoc', mul_comm macT macQ, mul_comm macT (x' a),
            mul_div_mul_right _ _ ht]
        rw [k, eq_div_iff h1, sub_mul, one_mul, mul_assoc, mul_comm (x' b), ← mul_assoc,
          div_mul_cancel₀ _ h1]
      rw [n1, n2, div_div_div_eq, div_div, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero ht h1) h2) (mul_ne_zero h2 ht)]
      ring
    have e3 : ∀ b ∈ univ.erase a, (macT * y' a - y' b) / (y' a - y' b) = cc (x' b) (x' a) := by
      intro b hb
      simp only [hy', cc]
      have h1 := hx'0 a
      have h2 := hx'0 b
      have hne : b ≠ a := (mem_erase.1 hb).1
      have h4 : x' b - x' a ≠ 0 := sub_ne_zero.2 fun h => hne (hx'inj h)
      have h5 : macQ / (macT * x' a) - macQ / (macT * x' b) ≠ 0 :=
        sub_ne_zero.2 fun h => hne (hy'inj h).symm
      rw [div_eq_div_iff h5 h4]
      field_simp
    rw [e1, prod_congr rfl e2, prod_congr rfl e3]
    simp only [hx']
    ring
  rw [hL, hR, sum_prod_equiv e (fun i k => cc (x i) (x k) * (cc (x k) (macQ * x i) / macT)),
    sum_prod_equiv e (fun i k => cc (x k) (x i) * (cc (x i) (macQ * x k) / macT))] at hsymm
  have hsymm' := mul_left_cancel₀ hκ0 hsymm
  have hpull : ∀ (A B : Fin n → Fin n → QQt), ∑ i ∈ J, ∏ k ∈ J.erase i, A i k * (B i k / macT) =
      (∑ i ∈ J, ∏ k ∈ J.erase i, A i k * B i k) * (macT⁻¹) ^ (m - 1) := by
    intro A B
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← card_erase_of_mem hi, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, mul_assoc]
  rw [hpull, hpull] at hsymm'
  exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero ht)) hsymm'

/-- The case `i ∉ I`, summed over `i ∈ J = I ∪ {i}`. -/
theorem sum_Aprod_comm (J : Finset (Fin n)) (β : Fin n → ℤ) :
    ∑ i ∈ J, Aprod {i} (uPt β) * Aprod (J.erase i) (scl macQ {i} (uPt β)) =
      ∑ i ∈ J, Aprod (J.erase i) (uPt β) * Aprod {i} (scl macQ (J.erase i) (uPt β)) := by
  rw [sum_congr rfl fun i hi => Aprod_mul_erase_left hi (uPt β),
    sum_congr rfl fun i hi => Aprod_mul_erase_right hi (uPt β), ← mul_sum, ← mul_sum]
  congr 1
  refine sum_prod_cc_symm J (uPt_injective β) (uPt_ne_zero β) fun i j => ?_
  have := uPt_mul_ne β i j 1 0 (by
    by_cases h : i = j
    · left; rw [h]; simp
    · right
      have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
      omega)
  simpa using this

/-! ### The commutation -/

theorem eval_uPt_macD_one {f : MvPolynomial (Fin n) QQt} (hf : f.IsSymmetric) (β : Fin n → ℤ) :
    eval (uPt β) (macD n 1 macQ macT f) =
      ∑ i : Fin n, Aco {i} β * eval (uPt (β + PairForm.indInt {i})) f := by
  rw [eval_uPt_macD hf, powersetCard_one, sum_map]
  rfl

theorem indInt_singleton_add_erase {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) :
    PairForm.indInt {i} + PairForm.indInt (J.erase i) = PairForm.indInt J := by
  funext j
  simp only [PairForm.indInt, Pi.add_apply, mem_singleton, mem_erase]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

/-- Regrouping the pairs `(i, I)` with `i ∉ I`, `|I| = r`, by `J = I ∪ {i}`. -/
theorem sum_not_mem_regroup {M : Type*} [AddCommMonoid M] (r : ℕ)
    (G : Fin n → Finset (Fin n) → M) :
    ∑ i : Fin n, ∑ I ∈ ((univ : Finset (Fin n)).powersetCard r).filter (fun I => i ∉ I), G i I =
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard (r + 1), ∑ i ∈ J, G i (J.erase i) := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, I⟩ h
    simp only [mem_sigma, mem_univ, mem_filter, mem_powersetCard, true_and] at h ⊢
    exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem h.2, h.1.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨J, i⟩ h
    simp only [mem_sigma, mem_univ, mem_filter, mem_powersetCard, true_and] at h ⊢
    refine ⟨⟨subset_univ _, ?_⟩, notMem_erase _ _⟩
    rw [card_erase_of_mem h.2, h.1.2]
    rfl
  · rintro ⟨i, I⟩ h
    simp only [mem_sigma, mem_univ, mem_filter, mem_powersetCard, true_and] at h
    simp [erase_insert h.2]
  · rintro ⟨J, i⟩ h
    simp only [mem_sigma, mem_univ, mem_filter, mem_powersetCard, true_and] at h
    simp [insert_erase h.2]
  · rintro ⟨i, I⟩ h
    simp only [mem_sigma, mem_univ, mem_filter, mem_powersetCard, true_and] at h
    simp [erase_insert h.2]

/-
Proof (ours; the statement is part of Macdonald VI (4.15)--(4.16), p. 324, where the commutation
of the $D_n^r$ is a consequence of VI (4.15). The book has no direct proof, so nothing of the
book is followed here except VI (3.4)$_r$ and the symmetry behind VI (3.12) for $r=1$).

Let $f$ be symmetric, $x=u_\beta$, $\beta\in\mathbb Z^n$, and
$c(a,b)=\dfrac{ta-b}{a-b}$. By VI (3.4)$_r$ (`eval_uPt_macD`, `macdonald1995_vi_eq_3_5_r_vandermonde_shift_ratio`),
\[ (D_n^rf)(x)=\sum_{|I|=r}A_I(x)\,f(T_{q,I}x),\qquad
   A_I(x)=t^{\binom r2}\prod_{i\in I,\ j\notin I}c(x_i,x_j) , \]
and $T_{q,I}u_\beta=u_{\beta+\varepsilon_I}$. Hence
\[ (D_n^1D_n^rf)(x)=\sum_{i}\sum_{|I|=r}A_i(x)A_I(T_{q,i}x)\,f(T_{q,i}T_{q,I}x),\qquad
   (D_n^rD_n^1f)(x)=\sum_{i}\sum_{|I|=r}A_I(x)A_i(T_{q,I}x)\,f(T_{q,i}T_{q,I}x). \]
(a) For $i\in I$, $A_i(x)A_I(T_{q,i}x)=A_I(x)A_i(T_{q,I}x)$: both sides are
$\prod_{j\in I-i}c(x_i,x_j)\prod_{j\notin I}c(x_i,x_j)c(qx_i,x_j)
\prod_{k\in I-i,\,j\notin I}c(x_k,x_j)$, since $c(qa,qb)=c(a,b)$ (`Aprod_comm_mem`).
(b) For $i\notin I$ put $J=I\cup\{i\}$; the argument of $f$ is $T_{q,J}x$ for every $i\in J$.
With $C_J=\prod_{k\in J,\,j\notin J}c(x_k,x_j)$,
\[ A_i(x)A_{J-i}(T_{q,i}x)=t^{\binom r2}C_J\prod_{k\in J-i}c(x_i,x_k)c(x_k,qx_i),\qquad
   A_{J-i}(x)A_i(T_{q,J-i}x)=t^{\binom r2}C_J\prod_{k\in J-i}c(x_k,x_i)c(x_i,qx_k) \]
(`Aprod_mul_erase_left`, `Aprod_mul_erase_right`), and
\[ \sum_{i\in J}\prod_{k\in J-i}c(x_i,x_k)c(x_k,qx_i)
   =\sum_{i\in J}\prod_{k\in J-i}c(x_k,x_i)c(x_i,qx_k) \tag{$*$} \]
(`sum_prod_cc_symm`). To prove $(*)$, let $S(x,y)=\sum_iA_i(x)\prod_j\frac{1-x_iy_j}{1-tx_iy_j}$
for the variables $x_k$, $k\in J$. $S(x,y)=S(y,x)$ is `kernelSum_symm`
(`KernelSymmetry.lean`, the identity behind VI (3.12) for $r=1$). For $y_k=q/(tx_k)$,
$\frac{1-x_iy_k}{1-tx_iy_k}=c(x_k,qx_i)/t$ for $k\ne i$ and $=\frac{1-q/t}{1-q}$ for $k=i$, and
$\frac{ty_i-y_k}{y_i-y_k}=c(x_k,x_i)$, $\frac{1-y_ix_k}{1-ty_ix_k}=c(x_i,qx_k)/t$. So $S(x,y)$
and $S(y,x)$ are the two sides of $(*)$ times $\frac{1-q/t}{1-q}\,t^{1-|J|}$.
(c) The two polynomials $D_n^1D_n^rf$ and $D_n^rD_n^1f$ agree at every $u_\beta$, and these
points are Zariski dense (`PairForm.poly_eq_zero_of_eval_zero_on_D`).
-/
/-- **`D_n^1` and `D_n^r` commute on symmetric polynomials.** -/
theorem macD_one_comm {r : ℕ} {f : MvPolynomial (Fin n) QQt} (hf : f.IsSymmetric) :
    macD n 1 macQ macT (macD n r macQ macT f) = macD n r macQ macT (macD n 1 macQ macT f) := by
  classical
  rw [← sub_eq_zero]
  refine PairForm.poly_eq_zero_of_eval_zero_on_D (fun j : Fin n => macT ^ (n - 1 - (j : ℕ)))
    (fun j => pow_ne_zero _ macT_ne_zero) 0 _ fun β _ => ?_
  show eval (uPt β) _ = 0
  rw [map_sub, sub_eq_zero, eval_uPt_macD_one (macdonald1995_vi_sec_3_macd_preserves_symmetric hf),
    eval_uPt_macD (macdonald1995_vi_sec_3_macd_preserves_symmetric hf)]
  have e1 : ∀ γ : Fin n → ℤ, eval (uPt γ) (macD n r macQ macT f) =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
        Aco I γ * eval (uPt (γ + PairForm.indInt I)) f := fun γ => eval_uPt_macD hf γ
  have e2 : ∀ γ : Fin n → ℤ, eval (uPt γ) (macD n 1 macQ macT f) =
      ∑ i : Fin n, Aco {i} γ * eval (uPt (γ + PairForm.indInt {i})) f :=
    fun γ => eval_uPt_macD_one hf γ
  simp only [e1, e2, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)).powersetCard r)]
  -- both sides are sums over `i` and `I`
  set c := macT ^ (∑ a ∈ range 1, a) * macT ^ (∑ a ∈ range r, a) with hc
  set F : Fin n → Finset (Fin n) → QQt := fun i I =>
    eval (uPt (β + PairForm.indInt {i} + PairForm.indInt I)) f with hF
  have hlhs : ∀ i : Fin n, ∀ I ∈ (univ : Finset (Fin n)).powersetCard r,
      Aco {i} β * (Aco I (β + PairForm.indInt {i}) *
        eval (uPt (β + PairForm.indInt {i} + PairForm.indInt I)) f) =
      c * (Aprod {i} (uPt β) * Aprod I (scl macQ {i} (uPt β))) * F i I := by
    intro i I hI
    rw [Aco_eq, Aco_eq, card_singleton, (mem_powersetCard.1 hI).2, ← scl_macQ_uPt, hc, hF]
    ring
  have hrhs : ∀ i : Fin n, ∀ I ∈ (univ : Finset (Fin n)).powersetCard r,
      Aco I β * (Aco {i} (β + PairForm.indInt I) *
        eval (uPt (β + PairForm.indInt I + PairForm.indInt {i})) f) =
      c * (Aprod I (uPt β) * Aprod {i} (scl macQ I (uPt β))) * F i I := by
    intro i I hI
    rw [Aco_eq, Aco_eq, card_singleton, (mem_powersetCard.1 hI).2, ← scl_macQ_uPt, hc, hF,
      add_right_comm]
    ring
  rw [sum_congr rfl fun i _ => sum_congr rfl (hlhs i),
    sum_congr rfl fun i _ => sum_congr rfl (hrhs i)]
  -- split by `i ∈ I`
  have hsplit : ∀ G : Fin n → Finset (Fin n) → QQt,
      ∑ i : Fin n, ∑ I ∈ (univ : Finset (Fin n)).powersetCard r, G i I =
        ∑ i : Fin n, ∑ I ∈ ((univ : Finset (Fin n)).powersetCard r).filter (fun I => i ∈ I),
          G i I +
        ∑ J ∈ (univ : Finset (Fin n)).powersetCard (r + 1), ∑ i ∈ J, G i (J.erase i) := by
    intro G
    rw [← sum_not_mem_regroup, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit, hsplit]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun I hI => ?_
    rw [Aprod_comm_mem (mem_filter.1 hI).2]
  · refine sum_congr rfl fun J _ => ?_
    have hFJ : ∀ i ∈ J, F i (J.erase i) = eval (uPt (β + PairForm.indInt J)) f := by
      intro i hi
      rw [hF]
      simp only
      rw [add_assoc, indInt_singleton_add_erase hi]
    have hL' : ∑ i ∈ J, c * (Aprod {i} (uPt β) * Aprod (J.erase i) (scl macQ {i} (uPt β))) *
        F i (J.erase i) =
        c * (∑ i ∈ J, Aprod {i} (uPt β) * Aprod (J.erase i) (scl macQ {i} (uPt β))) *
          eval (uPt (β + PairForm.indInt J)) f := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun i hi => by rw [hFJ i hi]
    have hR' : ∑ i ∈ J, c * (Aprod (J.erase i) (uPt β) *
        Aprod {i} (scl macQ (J.erase i) (uPt β))) * F i (J.erase i) =
        c * (∑ i ∈ J, Aprod (J.erase i) (uPt β) * Aprod {i} (scl macQ (J.erase i) (uPt β))) *
          eval (uPt (β + PairForm.indInt J)) f := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun i hi => by rw [hFJ i hi]
    rw [hL', hR', sum_Aprod_comm]

end MacPieri

end
