import StanleyConj.UnionChart

/-!
# Proposition 10.5: the algebra of the counts

This file proves the elementary algebra of the counts in Proposition 10.5 of
`union_correspondence_note.tex` (`stanley/hidden_structure_2/`, version of 7 December 2026, ours and
unpublished, called the note): the triples of `𝔏_{6,6}` supported at the origin form a set of
dimension at least `12`. The proof there uses triples `(f, g_1, g_2)` with `f ∈ 𝔪^3/𝔪^6` and
`g_1, g_2 ∈ 𝔪^2/𝔪^4`, where `𝔪 = (x, y)`, whose lowest forms `f_3`, `q_1`, `q_2` are nonzero with
`f_3` prime to `q_1 q_2`. The ideals are
`I_i = (f, g_i) + 𝔪^4`, of colength `6`, and `I = (f, g_1 g_2) + 𝔪^6`, of colength `12`.

The elementary algebra used there:
* `finrank_quot_maxIdeal0_pow`: `dim ℂ[x, y]/𝔪^k = k(k+1)/2`. So `dim 𝔪^3/𝔪^6 = 21 - 6 = 15` and
  `dim 𝔪^2/𝔪^4 = 10 - 3 = 7`, and the parameter space has dimension `15 + 7 + 7 = 29`.
* `finrank_map_add_colength`: for an ideal `I ⊇ 𝔪^b`, `dim I/𝔪^b + colength(I) = b(b+1)/2`. So
  `dim I/𝔪^6 = 21 - 12 = 9` and `dim I_i/𝔪^4 = 10 - 6 = 4`, and the fibres of the map
  `(f, g_1, g_2) ↦ (I_1, I_2, I)` have dimension at most `9 + 4 + 4 = 17`.
* `colength_span_coprime_forms`: for coprime forms `f`, `g` of degrees `a, b ≥ 1`, `(f, g)` has
  colength `a b` and contains `𝔪^{a+b-1}`. So `(f_3, q_i)` has colength `6` and contains `𝔪^4`,
  and `(f_3, q_1 q_2)` has colength `12` and contains `𝔪^6`.

Not here: that the ideal of the lowest forms of the `𝔪`-primary component of `(f, g_i)` is
`(f_3, q_i)`. The note obtains this from the intersection multiplicity of two curves without a
common tangent, a standard result that is not formalized. Also not here: Lemma 10.4, that the
triples lie in `𝔏_{6,6}`.
-/

open MvPolynomial

namespace UnionCorr

noncomputable section

/-- The maximal ideal `𝔪 = (x, y)` of the origin. -/
def maxIdeal0 : Ideal Plane := Ideal.span {X 0, X 1}

/-! ### Helpers

`low m` is the span of the monomials of total degree `< m`, and `high m` the span of those of
total degree `≥ m`. They are complementary, `high m = 𝔪^m`, and `dim low m = m(m+1)/2`.

For forms `f`, `g` of degrees `a`, `b` without a common factor and `J = (f, g)`: the map
`(u, v) ↦ f u + g v` from `low (n - a) × low (n - b)` has image `J ∩ low n` (truncation) and kernel
`{(g h, -f h) : h ∈ low (n - a - b)}` (coprimality). So `J + 𝔪^n` has codimension
`T(n) - T(n-a) - T(n-b) + T(n-a-b)`, with `T(m) = m(m+1)/2`, which equals `a b` for
`n ≥ a + b - 1`. The subspaces `J + 𝔪^n` for `n ≥ a + b - 1` are therefore all equal, and every
polynomial lies in `low n` for large `n`, so `𝔪^{a+b-1} ⊆ J`. -/

namespace DFails

/-- The total degree `d 0 + d 1` of an exponent in two variables. -/
abbrev deg (d : Fin 2 →₀ ℕ) : ℕ := d 0 + d 1

/-- Polynomials all of whose monomials have total degree `< m`. -/
def low (m : ℕ) : Submodule ℂ Plane := restrictSupport ℂ {d | deg d < m}

/-- Polynomials all of whose monomials have total degree `≥ m`. -/
def high (m : ℕ) : Submodule ℂ Plane := restrictSupport ℂ {d | m ≤ deg d}

theorem mem_low {m : ℕ} {p : Plane} : p ∈ low m ↔ ∀ d ∈ p.support, deg d < m := by
  rw [low, mem_restrictSupport_iff]
  exact ⟨fun h d hd => h hd, fun h d hd => h d hd⟩

theorem mem_high {m : ℕ} {p : Plane} : p ∈ high m ↔ ∀ d ∈ p.support, m ≤ deg d := by
  rw [high, mem_restrictSupport_iff]
  exact ⟨fun h d hd => h hd, fun h d hd => h d hd⟩

theorem degree_eq (d : Fin 2 →₀ ℕ) : d.degree = deg d := by
  rw [Finsupp.degree_apply]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  simp [Fin.sum_univ_two]

theorem isCompl_high_low (m : ℕ) : IsCompl (high m) (low m) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro p h1 h2
    rw [mem_high] at h1
    rw [mem_low] at h2
    rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro d hd
    have := h1 d hd
    have := h2 d hd
    omega
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    rw [p.as_sum, ← Finset.sum_filter_add_sum_filter_not p.support (fun d => m ≤ deg d)]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun d hd => ?_)
      (Submodule.sum_mem _ fun d hd => ?_)
    · rw [high, monomial_mem_restrictSupport]
      exact Or.inl (Finset.mem_filter.1 hd).2
    · rw [low, monomial_mem_restrictSupport]
      exact Or.inl (show deg d < m from not_le.1 (Finset.mem_filter.1 hd).2)

theorem exists_add_of_mem_support_mul {p q : Plane} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ (p * q).support) : ∃ d1 ∈ p.support, ∃ d2 ∈ q.support, d1 + d2 = d := by
  classical
  have := support_mul p q hd
  rcases Finset.mem_add.1 this with ⟨d1, h1, d2, h2, rfl⟩
  exact ⟨d1, h1, d2, h2, rfl⟩

theorem deg_add (d1 d2 : Fin 2 →₀ ℕ) : deg (d1 + d2) = deg d1 + deg d2 := by
  simp only [deg, Finsupp.add_apply]; ring

theorem mul_mem_high {m m' : ℕ} {p q : Plane} (hp : p ∈ high m) (hq : q ∈ high m') :
    p * q ∈ high (m + m') := by
  rw [mem_high] at *
  intro d hd
  obtain ⟨d1, h1, d2, h2, rfl⟩ := exists_add_of_mem_support_mul hd
  rw [deg_add]; exact add_le_add (hp d1 h1) (hq d2 h2)

theorem deg_of_isHomogeneous {f : Plane} {a : ℕ} (hf : f.IsHomogeneous a) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ f.support) : deg d = a := by
  by_contra h
  exact (mem_support_iff.1 hd) (hf.coeff_eq_zero (by rwa [degree_eq]))

theorem mem_high_of_isHomogeneous {f : Plane} {a : ℕ} (hf : f.IsHomogeneous a) : f ∈ high a :=
  mem_high.2 fun _ hd => (deg_of_isHomogeneous hf hd).ge

theorem mul_mem_low {n a : ℕ} {p f : Plane} (hp : p ∈ low (n - a)) (hf : f.IsHomogeneous a) :
    f * p ∈ low n := by
  rw [mem_low] at *
  intro d hd
  obtain ⟨d1, h1, d2, h2, rfl⟩ := exists_add_of_mem_support_mul hd
  rw [deg_add, deg_of_isHomogeneous hf h1]
  have := hp d2 h2; omega

theorem high_anti {m m' : ℕ} (h : m ≤ m') : high m' ≤ high m := fun _ hp =>
  mem_high.2 fun d hd => le_trans h (mem_high.1 hp d hd)

/-- If `g ≠ 0` is a form of degree `b` and `g h` has degree `< m`, then `h` has degree `< m - b`. -/
theorem mem_low_of_mul {g h : Plane} {b m : ℕ} (hg0 : g ≠ 0) (hg : g.IsHomogeneous b)
    (hgh : g * h ∈ low m) : h ∈ low (m - b) := by
  by_cases h0 : h = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hne : h.support.Nonempty := by
    rwa [support_nonempty]
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image h.support deg hne
  set j := deg d0
  set ht := homogeneousComponent j h
  have hht : ht ≠ 0 := by
    intro h'
    have := congrArg (coeff d0) h'
    rw [coeff_homogeneousComponent, if_pos (by rw [degree_eq]), coeff_zero] at this
    exact (mem_support_iff.1 hd0) this
  have hrest : h - ht ∈ low j := by
    rw [mem_low]
    intro d hd
    rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent, degree_eq] at hd
    have hle : deg d ≤ j := by
      apply hmax
      rw [mem_support_iff]
      intro hc; apply hd; split_ifs <;> simp [hc]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd (by rw [if_pos heq, sub_self]) hd
  have hprod : (g * ht).IsHomogeneous (b + j) := hg.mul (homogeneousComponent_isHomogeneous _ _)
  have hne2 : (g * ht).support.Nonempty := by
    rw [support_nonempty]; exact mul_ne_zero hg0 hht
  obtain ⟨d, hd⟩ := hne2
  have hdeg : deg d = b + j := deg_of_isHomogeneous hprod hd
  have hlow : g * (h - ht) ∈ low (b + j) := mul_mem_low (by simpa using hrest) hg
  have hcoef : coeff d (g * (h - ht)) = 0 := by
    by_contra hc
    have := mem_low.1 hlow d (mem_support_iff.2 hc); omega
  have hdgh : d ∈ (g * h).support := by
    rw [mem_support_iff]
    have : g * h = g * ht + g * (h - ht) := by ring
    rw [this, coeff_add, hcoef, add_zero]; exact mem_support_iff.1 hd
  have hm := mem_low.1 hgh d hdgh
  rw [mem_low]
  intro e he
  have := hmax e he
  omega

theorem sum_range_succ_id (m : ℕ) : ∑ s ∈ Finset.range m, (s + 1) = m * (m + 1) / 2 := by
  symm; apply Nat.div_eq_of_eq_mul_left (by norm_num)
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul (∑ s ∈ Finset.range m, (s + 1)), ← ih]; ring

/-- The pairs `(i, j)` with `i + j < m`. -/
def lowFinset (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range m).biUnion Finset.HasAntidiagonal.antidiagonal

theorem mem_lowFinset {m : ℕ} (p : ℕ × ℕ) : p ∈ lowFinset m ↔ p.1 + p.2 < m := by
  simp [lowFinset, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]

theorem card_lowFinset (m : ℕ) : (lowFinset m).card = m * (m + 1) / 2 := by
  classical
  rw [lowFinset, Finset.card_biUnion]
  · simp [Finset.Nat.card_antidiagonal, sum_range_succ_id]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.2 fun p h1 h2 => hxy (by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2; omega)

/-- The exponents of total degree `< m` and the pairs `(i, j)` with `i + j < m`. -/
def lowEquiv (m : ℕ) : ↥({d | deg d < m} : Set (Fin 2 →₀ ℕ)) ≃ ↥(lowFinset m) :=
  ((Finsupp.equivFunOnFinite).trans (piFinTwoEquiv fun _ => ℕ)).subtypeEquiv
    (fun d => by rw [mem_lowFinset]; rfl)

instance (m : ℕ) : Finite ↥({d | deg d < m} : Set (Fin 2 →₀ ℕ)) :=
  Finite.of_equiv _ (lowEquiv m).symm

instance (m : ℕ) : Module.Finite ℂ (low m) := Module.Finite.of_basis (basisRestrictSupport ℂ _)

theorem finrank_low (m : ℕ) : Module.finrank ℂ (low m) = m * (m + 1) / 2 := by
  rw [low, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ _),
    Nat.card_congr (lowEquiv m), Nat.card_eq_finsetCard, card_lowFinset]

theorem mem_high_zero (p : Plane) : p ∈ high 0 := mem_high.2 fun _ _ => Nat.zero_le _

/-- `high m` as an ideal. -/
def highIdeal (m : ℕ) : Ideal Plane where
  carrier := high m
  add_mem' := (high m).add_mem
  zero_mem' := (high m).zero_mem
  smul_mem' c p hp := by simpa using mul_mem_high (mem_high_zero c) hp

theorem maxIdeal0_pow_le (k : ℕ) : maxIdeal0 ^ k ≤ highIdeal k := by
  induction k with
  | zero => intro p _; exact mem_high_zero p
  | succ k ih =>
    rw [pow_succ]
    have h1 : maxIdeal0 ≤ highIdeal 1 := by
      refine Ideal.span_le.2 fun x hx => ?_
      rcases hx with rfl | rfl
      · exact mem_high_of_isHomogeneous (isHomogeneous_X ℂ 0)
      · exact mem_high_of_isHomogeneous (isHomogeneous_X ℂ 1)
    exact Ideal.mul_le.2 fun r hr s hs => mul_mem_high (ih hr) (h1 hs)

theorem monomial_mem_pow (d : Fin 2 →₀ ℕ) (c : ℂ) : monomial d c ∈ maxIdeal0 ^ (deg d) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
    (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
    (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))

theorem mem_maxIdeal0_pow {k : ℕ} {p : Plane} : p ∈ maxIdeal0 ^ k ↔ p ∈ high k := by
  refine ⟨fun h => maxIdeal0_pow_le k h, fun hp => ?_⟩
  rw [as_sum p]
  exact Ideal.sum_mem _ fun d hd =>
    Ideal.pow_le_pow_right (mem_high.1 hp d hd) (monomial_mem_pow _ _)

theorem restrictScalars_maxIdeal0_pow (k : ℕ) : (maxIdeal0 ^ k).restrictScalars ℂ = high k := by
  ext p; exact mem_maxIdeal0_pow

instance (m : ℕ) : FiniteDimensional ℂ (Plane ⧸ high m) :=
  Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _ (isCompl_high_low m)).symm

/-- If `V ⊔ S` is everything and `V` is finite-dimensional, then `Plane ⧸ S` is
finite-dimensional and `dim Plane/S + dim (V ⊓ S) = dim V`. -/
theorem quot_of_sup_eq_top (V S : Submodule ℂ Plane) [FiniteDimensional ℂ V] (h : V ⊔ S = ⊤) :
    FiniteDimensional ℂ (Plane ⧸ S) ∧
      Module.finrank ℂ (Plane ⧸ S) + Module.finrank ℂ ↥(V ⊓ S) = Module.finrank ℂ V := by
  set ψ : V →ₗ[ℂ] Plane ⧸ S := S.mkQ ∘ₗ V.subtype
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective S x
    have : y ∈ V ⊔ S := by rw [h]; trivial
    obtain ⟨v, hv, s, hs, rfl⟩ := Submodule.mem_sup.1 this
    refine ⟨⟨v, hv⟩, ?_⟩
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]; simpa using S.neg_mem hs
  have hfin : FiniteDimensional ℂ (Plane ⧸ S) := Module.Finite.of_surjective ψ hsurj
  refine ⟨hfin, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  have h2 : Module.finrank ℂ (LinearMap.ker ψ) = Module.finrank ℂ ↥(V ⊓ S) := by
    rw [← Submodule.finrank_map_subtype_eq V (LinearMap.ker ψ), LinearMap.ker_comp,
      Submodule.ker_mkQ, Submodule.map_comap_subtype]
  omega

/-- The third isomorphism theorem, as a count of dimensions. -/
theorem finrank_map_mkQ_add (S S' : Submodule ℂ Plane) (h : S ≤ S')
    [FiniteDimensional ℂ (Plane ⧸ S)] :
    Module.finrank ℂ (S'.map S.mkQ) + Module.finrank ℂ (Plane ⧸ S') =
      Module.finrank ℂ (Plane ⧸ S) := by
  rw [← (Submodule.quotientQuotientEquivQuotient S S' h).finrank_eq, add_comm]
  exact Submodule.finrank_quotient_add_finrank _

/-! #### Two forms without a common factor -/

/-- The ideal `(f, g)` as a `ℂ`-subspace. -/
abbrev spanJ (f g : Plane) : Submodule ℂ Plane := (Ideal.span {f, g}).restrictScalars ℂ

/-- Every polynomial `u` is `u₁ + u₂` with `u₁` of total degree `< m` (in `low m`) and `u₂` with
all monomials of total degree `≥ m` (in `high m`). -/
theorem exists_split (m : ℕ) (u : Plane) : ∃ u₁ ∈ low m, ∃ u₂ ∈ high m, u = u₁ + u₂ := by
  have : u ∈ high m ⊔ low m := by rw [(isCompl_high_low m).sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 this
  exact ⟨z, hz, y, hy, add_comm _ _⟩

theorem eq_zero_of_low_high {n : ℕ} {p : Plane} (h1 : p ∈ low n) (h2 : p ∈ high n) : p = 0 := by
  have hp : p ∈ high n ⊓ low n := ⟨h2, h1⟩
  rw [(isCompl_high_low n).inf_eq_bot] at hp
  exact (Submodule.mem_bot ℂ).1 hp

theorem mul_left_mem_spanJ (f g u v : Plane) : f * u + g * v ∈ spanJ f g := by
  rw [Submodule.restrictScalars_mem]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

variable {f g : Plane} {a b : ℕ}

/-- Truncation of an element of `(f, g)` to the monomials of degree less than `n`. -/
theorem trunc (n : ℕ) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) {p : Plane}
    (hp : p ∈ spanJ f g) :
    ∃ u ∈ low (n - a), ∃ v ∈ low (n - b), p - (f * u + g * v) ∈ high n := by
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hp
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_split (n - a) c
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := exists_split (n - b) d
  refine ⟨c₁, hc₁, d₁, hd₁, ?_⟩
  have e : (c₁ + c₂) * f + (d₁ + d₂) * g - (f * c₁ + g * d₁) = f * c₂ + g * d₂ := by ring
  rw [e]
  refine Submodule.add_mem _ (high_anti ?_ (mul_mem_high (mem_high_of_isHomogeneous hf) hc₂))
    (high_anti ?_ (mul_mem_high (mem_high_of_isHomogeneous hg) hd₂)) <;> omega

theorem low_inf_sup_le (n : ℕ) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) :
    low n ⊓ (spanJ f g ⊔ high n) ≤ spanJ f g := by
  rintro p ⟨hp1, hp2⟩
  obtain ⟨j, hj, h, hh, rfl⟩ := Submodule.mem_sup.1 hp2
  obtain ⟨u, hu, v, hv, hr⟩ := trunc n hf hg hj
  have hlow : f * u + g * v ∈ low n :=
    Submodule.add_mem _ (mul_mem_low hu hf) (mul_mem_low hv hg)
  have h0 : j + h - (f * u + g * v) = 0 := by
    refine eq_zero_of_low_high (Submodule.sub_mem _ hp1 hlow) ?_
    have e : j + h - (f * u + g * v) = (j - (f * u + g * v)) + h := by ring
    rw [e]; exact Submodule.add_mem _ hr hh
  rw [sub_eq_zero.1 h0]; exact mul_left_mem_spanJ f g u v

/-- The map `(u, v) ↦ f u + g v` on polynomials of degrees `< n - a` and `< n - b`. -/
def phi (f g : Plane) (a b n : ℕ) : (low (n - a) × low (n - b)) →ₗ[ℂ] Plane :=
  ((LinearMap.mulLeft ℂ f) ∘ₗ (low (n - a)).subtype).coprod
    ((LinearMap.mulLeft ℂ g) ∘ₗ (low (n - b)).subtype)

/-- The map `phi f g a b n` sends `(u, v)` to `f u + g v`. -/
theorem phi_apply {n : ℕ} (x : low (n - a) × low (n - b)) :
    phi f g a b n x = f * x.1 + g * x.2 := rfl

theorem range_phi (n : ℕ) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) :
    LinearMap.range (phi f g a b n) = spanJ f g ⊓ low n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [phi_apply]
    exact ⟨mul_left_mem_spanJ f g _ _,
      Submodule.add_mem _ (mul_mem_low x.1.2 hf) (mul_mem_low x.2.2 hg)⟩
  · rintro p ⟨hpJ, hpl⟩
    obtain ⟨u, hu, v, hv, hr⟩ := trunc n hf hg hpJ
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
    rw [phi_apply]
    have hlow : f * u + g * v ∈ low n :=
      Submodule.add_mem _ (mul_mem_low hu hf) (mul_mem_low hv hg)
    exact (sub_eq_zero.1 (eq_zero_of_low_high (Submodule.sub_mem _ hpl hlow) hr)).symm

/-- The map `h ↦ (g h, -f h)` onto the kernel of `phi`. -/
def psi (f g : Plane) (a b n : ℕ) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) :
    low (n - a - b) →ₗ[ℂ] (low (n - a) × low (n - b)) :=
  LinearMap.prod
    (((LinearMap.mulLeft ℂ g) ∘ₗ (low (n - a - b)).subtype).codRestrict (low (n - a))
      (fun h => mul_mem_low h.2 hg))
    ((-((LinearMap.mulLeft ℂ f) ∘ₗ (low (n - a - b)).subtype)).codRestrict (low (n - b))
      (fun h => Submodule.neg_mem _ (mul_mem_low (by rw [Nat.sub_right_comm]; exact h.2) hf)))

theorem psi_injective {n : ℕ} (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hg0 : g ≠ 0) :
    Function.Injective (psi f g a b n hf hg) := by
  intro h1 h2 heq
  have := congrArg (fun x => (x.1 : Plane)) heq
  simp only [psi, LinearMap.prod_apply, Pi.prod, LinearMap.codRestrict_apply, LinearMap.coe_comp,
    Function.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply] at this
  exact Subtype.ext (mul_left_cancel₀ hg0 this)

theorem ker_phi {n : ℕ} (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hg0 : g ≠ 0)
    (hfg : IsRelPrime f g) :
    LinearMap.ker (phi f g a b n) = LinearMap.range (psi f g a b n hf hg) := by
  apply le_antisymm
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hx
    rw [LinearMap.mem_ker, phi_apply] at hx
    simp only at hx
    obtain ⟨h, rfl⟩ : g ∣ u := hfg.symm.dvd_of_dvd_mul_left ⟨-v, by linear_combination hx⟩
    have hv' : v = -(f * h) := by
      have := mul_left_cancel₀ hg0 (show g * (f * h + v) = g * 0 by linear_combination hx)
      linear_combination this
    subst hv'
    refine ⟨⟨h, mem_low_of_mul hg0 hg hu⟩, ?_⟩
    rfl
  · rintro _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker, phi_apply]
    show f * (g * h) + g * (-(f * h)) = 0
    ring

theorem finrank_spanJ_inf_low (n : ℕ) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b)
    (hg0 : g ≠ 0) (hfg : IsRelPrime f g) :
    Module.finrank ℂ ↥(spanJ f g ⊓ low n) + (n - a - b) * (n - a - b + 1) / 2 =
      (n - a) * (n - a + 1) / 2 + (n - b) * (n - b + 1) / 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (phi f g a b n)
  rw [range_phi n hf hg, ker_phi hf hg hg0 hfg,
    LinearMap.finrank_range_of_inj (psi_injective hf hg hg0), Module.finrank_prod, finrank_low,
    finrank_low, finrank_low] at h1
  exact h1

theorem quot_spanJ_sup_high (n : ℕ) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) :
    FiniteDimensional ℂ (Plane ⧸ (spanJ f g ⊔ high n)) ∧
      Module.finrank ℂ (Plane ⧸ (spanJ f g ⊔ high n)) + Module.finrank ℂ ↥(spanJ f g ⊓ low n) =
        n * (n + 1) / 2 := by
  have htop : low n ⊔ (spanJ f g ⊔ high n) = ⊤ := by
    rw [eq_top_iff, ← (isCompl_high_low n).sup_eq_top, sup_comm]
    exact sup_le_sup_left le_sup_right _
  obtain ⟨hfin, h⟩ := quot_of_sup_eq_top (low n) _ htop
  have hinf : low n ⊓ (spanJ f g ⊔ high n) = spanJ f g ⊓ low n :=
    le_antisymm (le_inf (low_inf_sup_le n hf hg) inf_le_left)
      (le_inf inf_le_right (le_trans inf_le_left le_sup_left))
  rw [hinf, finrank_low] at h
  exact ⟨hfin, h⟩

theorem tri_mul_two (m : ℕ) : m * (m + 1) / 2 * 2 = m * (m + 1) :=
  Nat.div_mul_cancel (even_iff_two_dvd.1 (Nat.even_mul_succ_self m))

/-- `T(n-a) + T(n-b) + a b = T(n) + T(n-a-b)` for `n ≥ a + b - 1`, with `T(m) = m(m+1)/2`. -/
theorem tri_identity {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : a + b - 1 ≤ n) :
    (n - a) * (n - a + 1) / 2 + (n - b) * (n - b + 1) / 2 + a * b =
      n * (n + 1) / 2 + (n - a - b) * (n - a - b + 1) / 2 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a' + b' + 1 + c := ⟨n - (a' + b' + 1), by omega⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  rcases c with _ | c
  · rw [show a' + b' + 1 + 0 - (a' + 1) = b' by omega,
      show a' + b' + 1 + 0 - (b' + 1) = a' by omega, show b' - (b' + 1) = 0 by omega]
    simp only [add_zero, zero_mul, Nat.zero_div]
    have h1 := tri_mul_two b'
    have h2 := tri_mul_two a'
    have h3 := tri_mul_two (a' + b' + 1)
    nlinarith [h1, h2, h3]
  · rw [show a' + b' + 1 + (c + 1) - (a' + 1) = b' + c + 1 by omega,
      show a' + b' + 1 + (c + 1) - (b' + 1) = a' + c + 1 by omega,
      show b' + c + 1 - (b' + 1) = c by omega]
    have h1 := tri_mul_two (b' + c + 1)
    have h2 := tri_mul_two (a' + c + 1)
    have h3 := tri_mul_two (a' + b' + 1 + (c + 1))
    have h4 := tri_mul_two c
    nlinarith [h1, h2, h3, h4]

/-- For `n ≥ a + b - 1`, `J + 𝔪^n` has codimension `a b`. -/
theorem finrank_quot_spanJ_sup_high (n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : a + b - 1 ≤ n)
    (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hg0 : g ≠ 0) (hfg : IsRelPrime f g) :
    FiniteDimensional ℂ (Plane ⧸ (spanJ f g ⊔ high n)) ∧
      Module.finrank ℂ (Plane ⧸ (spanJ f g ⊔ high n)) = a * b := by
  obtain ⟨hfin, h1⟩ := quot_spanJ_sup_high n hf hg
  have h2 := finrank_spanJ_inf_low n hf hg hg0 hfg
  have h3 := tri_identity ha hb hn
  exact ⟨hfin, by linarith⟩

theorem not_isUnit_of_mem_high_one {p : Plane} (hp : p ∈ high 1) : ¬ IsUnit p := by
  rintro ⟨u, rfl⟩
  have h : ((u * ↑u⁻¹ : Plane)) ∈ high (1 + 0) := mul_mem_high hp (mem_high_zero _)
  rw [Units.mul_inv] at h
  have := mem_high.1 h 0 (by simp)
  simp [deg] at this

end DFails

/-- `dim ℂ[x, y]/𝔪^k = k(k+1)/2`, the number of monomials of degree `< k`. -/
theorem finrank_quot_maxIdeal0_pow (k : ℕ) :
    Module.finrank ℂ (Plane ⧸ maxIdeal0 ^ k) = k * (k + 1) / 2 := by
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ (maxIdeal0 ^ k)).finrank_eq,
    (Submodule.quotEquivOfEq _ _ (DFails.restrictScalars_maxIdeal0_pow k)).finrank_eq,
    (Submodule.quotientEquivOfIsCompl _ _ (DFails.isCompl_high_low k)).finrank_eq,
    DFails.finrank_low]

/-- For an ideal `I ⊇ 𝔪^b`: the image of `I` in `ℂ[x, y]/𝔪^b` has dimension `b(b+1)/2` minus the
colength of `I`. -/
theorem finrank_map_add_colength (I : Ideal Plane) (b : ℕ) (hI : maxIdeal0 ^ b ≤ I) :
    Module.finrank ℂ (Submodule.map (Ideal.Quotient.mkₐ ℂ (maxIdeal0 ^ b)).toLinearMap
        (I.restrictScalars ℂ)) + Module.finrank ℂ (Plane ⧸ I) = b * (b + 1) / 2 := by
  set S := (maxIdeal0 ^ b).restrictScalars ℂ
  set e := Submodule.Quotient.restrictScalarsEquiv ℂ (maxIdeal0 ^ b)
  haveI : FiniteDimensional ℂ (Plane ⧸ S) := by
    rw [show S = DFails.high b from DFails.restrictScalars_maxIdeal0_pow b]; infer_instance
  have hmap : (Ideal.Quotient.mkₐ ℂ (maxIdeal0 ^ b)).toLinearMap = e.toLinearMap ∘ₗ S.mkQ :=
    LinearMap.ext fun _ => rfl
  rw [hmap, Submodule.map_comp, LinearEquiv.finrank_map_eq,
    ← (Submodule.Quotient.restrictScalarsEquiv ℂ I).finrank_eq,
    DFails.finrank_map_mkQ_add S _ hI, e.finrank_eq, finrank_quot_maxIdeal0_pow]

/-- **Coprime forms.** If `f`, `g` are forms of degrees `a, b ≥ 1` without a common factor, then
`ℂ[x, y]/(f, g)` has dimension `a b`, and `(f, g)` contains `𝔪^{a+b-1}`. -/
theorem colength_span_coprime_forms (f g : Plane) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hfg : IsRelPrime f g) :
    Module.finrank ℂ (Plane ⧸ Ideal.span {f, g}) = a * b ∧
      maxIdeal0 ^ (a + b - 1) ≤ Ideal.span {f, g} := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact DFails.not_isUnit_of_mem_high_one
      (DFails.high_anti ha (DFails.mem_high_of_isHomogeneous hf)) (isRelPrime_zero_right.1 hfg)
  set J := DFails.spanJ f g
  set N := a + b - 1
  -- For `n ≥ a + b - 1`, the subspaces `J + 𝔪^n` all have codimension `a b`, so they coincide.
  have key : ∀ n, N ≤ n → J ⊔ DFails.high n = J ⊔ DFails.high N := by
    intro n hn
    obtain ⟨hfinn, hn'⟩ := DFails.finrank_quot_spanJ_sup_high n ha hb hn hf hg hg0 hfg
    obtain ⟨_, hN'⟩ := DFails.finrank_quot_spanJ_sup_high N ha hb le_rfl hf hg hg0 hfg
    have hle : J ⊔ DFails.high n ≤ J ⊔ DFails.high N :=
      sup_le_sup_left (DFails.high_anti hn) _
    haveI := hfinn
    have h := DFails.finrank_map_mkQ_add _ _ hle
    rw [hn', hN'] at h
    haveI : Module.Finite ℂ ↥(Submodule.map (J ⊔ DFails.high n).mkQ (J ⊔ DFails.high N)) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h0 : Submodule.map (J ⊔ DFails.high n).mkQ (J ⊔ DFails.high N) = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    refine le_antisymm hle fun x hx => ?_
    have : (J ⊔ DFails.high n).mkQ x ∈ Submodule.map (J ⊔ DFails.high n).mkQ
        (J ⊔ DFails.high N) := Submodule.mem_map_of_mem hx
    rwa [h0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  -- Hence `𝔪^N ⊆ J`: an element of `𝔪^N` of degree `< n` lies in `J + 𝔪^n`, so in `J`.
  have hhigh : DFails.high N ≤ J := by
    intro p hp
    have hpl : p ∈ DFails.low (max N (p.support.sup DFails.deg + 1)) :=
      DFails.mem_low.2 fun d hd => lt_of_lt_of_le
        (Nat.lt_succ_of_le (Finset.le_sup (f := DFails.deg) hd)) (le_max_right _ _)
    have hpJ : p ∈ J ⊔ DFails.high (max N (p.support.sup DFails.deg + 1)) := by
      rw [key _ (le_max_left _ _)]; exact Submodule.mem_sup_right hp
    exact DFails.low_inf_sup_le _ hf hg ⟨hpl, hpJ⟩
  obtain ⟨_, hN⟩ := DFails.finrank_quot_spanJ_sup_high N ha hb le_rfl hf hg hg0 hfg
  rw [sup_eq_left.2 hhigh] at hN
  refine ⟨?_, fun p hp => hhigh (DFails.mem_maxIdeal0_pow.1 hp)⟩
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ (Ideal.span {f, g})).finrank_eq]
  exact hN

end

end UnionCorr
