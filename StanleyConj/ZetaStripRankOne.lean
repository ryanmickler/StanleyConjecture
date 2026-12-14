import StanleyConj.ZetaStripInvariant

/-!
# The two rulings of the rank-one matrix cone

This is the linear preserver argument in §3 of `notes/geometric_symmetries/hook_matrix_cone.md`
(f9ffd46e, 12 December 2026). We use the image of the matrix units.
The inverse implication for the minors excludes a row and a column
having the same ruling. No classification theorem is assumed.
-/

open Matrix
namespace UnionCorr.StripCone
noncomputable section
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Vec" => Fin n → ℂ

/-- The two vectors have all two-row minors zero. On nonzero vectors
this means equality of their projective classes. -/
def Aligned (x y : Vec) : Prop := ∀ i k, x i * y k = x k * y i

/-- Alignment is symmetric. -/
theorem Aligned.symm {x y : Vec} (h : Aligned x y) : Aligned y x :=
  fun i k => by rw [mul_comm, h k i, mul_comm]

/-- Alignment with a nonzero vector gives an actual scalar multiple. -/
theorem Aligned.multiple {x y : Vec} (h : Aligned x y) (hy : y ≠ 0) :
    ∃ c : ℂ, ∀ i, x i = c * y i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
  change y k ≠ 0 at hk
  exact ⟨x k / y k, fun i => by rw [div_mul_eq_mul_div, eq_div_iff hk, h]⟩

/-- Transitivity uses a nonzero middle vector. -/
theorem Aligned.trans {x y z : Vec} (h : Aligned x y) (hy : y ≠ 0)
    (h' : Aligned y z) : Aligned x z := by
  obtain ⟨c, hc⟩ := h.multiple hy
  intro i k
  rw [hc, hc, mul_assoc, h', ← mul_assoc]

/-- Vanishing of the two by two minors of a nonzero matrix gives an
outer product with both vectors nonzero. -/
theorem RankOneCone.factor {A : Mat} (h : RankOneCone A) (ha : A ≠ 0) :
    ∃ x y : Vec, x ≠ 0 ∧ y ≠ 0 ∧ ∀ i j, A i j = x i * y j := by
  obtain ⟨p, q, hp⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! he
    exact ha (Matrix.ext he)
  refine ⟨fun i => A i q, fun j => A p j / A p q, ?_, ?_, ?_⟩
  · exact fun he => hp (congrFun he p)
  · intro he
    exact div_ne_zero hp hp (congrFun he q)
  · intro i j
    rw [← mul_div_assoc, eq_div_iff hp, h]

/-- The minor of a sum of outer products factors into a minor of each
pair of vectors. -/
theorem sum_rankOne_iff {A B : Mat} {x y u v : Vec}
    (ha : ∀ i j, A i j = x i * y j) (hb : ∀ i j, B i j = u i * v j) :
    RankOneCone (A + B) ↔ Aligned x u ∨ Aligned y v := by
  have he (i j k l) : (A + B) i j * (A + B) k l - (A + B) i l * (A + B) k j =
      (x i * u k - x k * u i) * (y j * v l - y l * v j) := by
    simp only [Matrix.add_apply, ha, hb]
    ring
  constructor
  · intro h
    by_cases hxu : Aligned x u
    · exact .inl hxu
    unfold Aligned at hxu
    push Not at hxu
    obtain ⟨i, k, hne⟩ := hxu
    right
    intro j l
    have h0 := he i j k l
    rw [h, sub_self, eq_comm, mul_eq_zero] at h0
    exact sub_eq_zero.mp (h0.resolve_left (sub_ne_zero.mpr hne))
  · intro h i j k l
    apply sub_eq_zero.mp
    rw [he]
    rcases h with h | h
    · rw [h, sub_self, zero_mul]
    · rw [h j l, sub_self, mul_zero]

/-- Two units have rank-at-most-one sum exactly on a common row or column. -/
theorem unit_sum_rankOne_iff (i j k l : Fin n) :
    RankOneCone (Matrix.single i j (1 : ℂ) + Matrix.single k l 1) ↔ i = k ∨ j = l := by
  constructor
  · intro h
    by_contra! hn
    have he := h i j k l
    simp [hn.1, hn.2, Ne.symm hn.1, Ne.symm hn.2] at he
  · rintro (rfl | rfl) a b c d
    · by_cases h : i = a
      · by_cases h' : i = c
        · subst a; subst c; simp [mul_comm]
        · simp [single_apply, h']
      · simp [single_apply, h]
    · by_cases h : j = b
      · by_cases h' : j = d
        · subst b; subst d; rfl
        · simp [single_apply, h']
      · simp [single_apply, h]

/-- Among vectors indexed by a single row, either all left or all
right projective factors agree. -/
private theorem ruling (x y : Fin n → Vec) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (h : ∀ i j, Aligned (x i) (x j) ∨ Aligned (y i) (y j)) :
    (∀ i j, Aligned (x i) (x j)) ∨ ∀ i j, Aligned (y i) (y j) := by
  by_cases he : ∀ i j, Aligned (x i) (x j)
  · exact .inl he
  push Not at he
  obtain ⟨a, b, hab⟩ := he
  have hu (i) : Aligned (y i) (y a) := by
    rcases h i a with hi | hi
    · have hn : ¬Aligned (x i) (x b) := fun hf => hab (hi.symm.trans (hx i) hf)
      exact ((h i b).resolve_left hn).trans (hy b) ((h a b).resolve_left hab).symm
    · exact hi
  exact .inr fun i j => (hu i).trans (hy a) (hu j).symm

/-- When one row has common left factor, all columns have common
right factor. A row and a column cannot have the same ruling, since
then they would give aligned factors at two opposite corners. -/
private theorem ruling_direct [Nontrivial (Fin n)] (x y : Fin n → Fin n → Vec)
    (hx : ∀ i j, x i j ≠ 0) (hy : ∀ i j, y i j ≠ 0)
    (h : ∀ i j k l, (Aligned (x i j) (x k l) ∨ Aligned (y i j) (y k l)) ↔ i = k ∨ j = l)
    (a : Fin n) (ha : ∀ j l, Aligned (x a j) (x a l)) :
    (∀ i j l, Aligned (x i j) (x i l)) ∧ ∀ j i k, Aligned (y i j) (y k j) := by
  have hv (j i k) : Aligned (y i j) (y k j) := by
    have hc := ruling (fun i => x i j) (fun i => y i j) (fun i => hx i j) (fun i => hy i j)
      (fun i k => (h i j k j).mpr (.inr rfl))
    refine hc.resolve_left (fun hf => ?_) i k
    obtain ⟨b, hb⟩ := exists_ne a
    obtain ⟨l, hl⟩ := exists_ne j
    have he := (h b j a l).mp (.inl ((hf b a).trans (hx a j) (ha j l)))
    exact he.elim hb (Ne.symm hl)
  refine ⟨fun i => ?_, hv⟩
  have hr := ruling (x i) (y i) (hx i) (hy i)
    (fun j l => (h i j i l).mpr (.inl rfl))
  refine hr.resolve_right (fun hf => ?_)
  obtain ⟨b, hb⟩ := exists_ne i
  obtain ⟨l, hl⟩ := exists_ne a
  have he := (h b a i l).mp (.inr ((hv a b i).trans (hy i a) (hf a l)))
  exact he.elim hb (Ne.symm hl)

/-- The four corners of a rectangle of matrix units, summed together,
give an outer product even if an index is repeated. -/
theorem rectangle_rankOne (a i j : Fin n) :
    RankOneCone (Matrix.single a a (1:ℂ) + Matrix.single i a 1 +
      Matrix.single a j 1 + Matrix.single i j 1) := by
  let d (p q : Fin n) : ℂ := if p = q then 1 else 0
  have he (r s p q : Fin n) : Matrix.single r s (1:ℂ) p q = d r p * d s q := by
    by_cases h : r = p <;> simp [Matrix.single_apply, d, h]
  intro p q r s
  simp only [Matrix.add_apply, he]
  ring

/-- The rectangular sum forces the four scalar coefficients to factor.
The determinants of the two pairs of vectors can be cancelled because
the factors in different rows and columns are distinct. -/
private theorem rectangle_scale {X Y : Fin n → Vec} {c : Fin n → Fin n → ℂ}
    {a i j : Fin n} {S : Mat} (hs : RankOneCone S)
    (he : ∀ p q, S p q =
      c a a * X a p * Y a q + c i a * X i p * Y a q +
      c a j * X a p * Y j q + c i j * X i p * Y j q)
    (hx : ¬Aligned (X a) (X i)) (hy : ¬Aligned (Y a) (Y j)) :
    c a a * c i j = c i a * c a j := by
  unfold Aligned at hx hy
  push Not at hx hy
  obtain ⟨p, r, hpr⟩ := hx
  obtain ⟨q, s, hqs⟩ := hy
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (c a a * c i j - c i a * c a j) *
    ((X a p * X i r - X a r * X i p) * (Y a q * Y j s - Y a s * Y j q)) = 0 from
      ?_)).resolve_right (mul_ne_zero (sub_ne_zero.mpr hpr) (sub_ne_zero.mpr hqs))
  have hm := hs p q r s
  simp only [he] at hm
  linear_combination hm

/-- A linear map with prescribed outer products on the matrix units
equals the corresponding left and right multiplications on all inputs. -/
private theorem by_units (P : Mat →ₗ[ℂ] Mat) (G H : Mat)
    (hp : ∀ i j p q, P (Matrix.single i j 1) p q = G p i * H j q) (A : Mat) :
    P A = G * A * H := by
  have h1 (i j : Fin n) : P (Matrix.single i j 1) = G * Matrix.single i j 1 * H := by
    ext p q
    rw [hp, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have h2 (i j : Fin n) (c : ℂ) : P (Matrix.single i j c) = G * Matrix.single i j c * H := by
    have he : Matrix.single i j c = c • Matrix.single i j (1:ℂ) := by simp
    rw [he, map_smul, h1, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.mul_sum, Matrix.sum_mul, h2]

/-- When the first ruling is preserved, the rectangular identities give
one change of bases on each side of the input matrix. -/
private theorem direct_form [Nontrivial (Fin n)] (P : Mat →ₗ[ℂ] Mat)
    (hp : Function.Injective P) (hP : ∀ A, RankOneCone A → RankOneCone (P A))
    (x y : Fin n → Fin n → Vec) (hx : ∀ i j, x i j ≠ 0) (hy : ∀ i j, y i j ≠ 0)
    (he : ∀ i j p q, P (Matrix.single i j 1) p q = x i j p * y i j q)
    (h : ∀ i j k l, (Aligned (x i j) (x k l) ∨ Aligned (y i j) (y k l)) ↔ i = k ∨ j = l)
    (a : Fin n) (ha : ∀ j l, Aligned (x a j) (x a l)) :
    ∃ G H : Mat, ∀ A, P A = G * A * H := by
  obtain ⟨hr, hc⟩ := ruling_direct x y hx hy h a ha
  choose u hu using fun i j => (hr i j a).multiple (hx i a)
  choose v hv using fun i j => (hc j i a).multiple (hy a j)
  let X := fun i => x i a
  let Y := fun j => y a j
  let c := fun i j => u i j * v i j
  have hf (i j p q) : P (Matrix.single i j 1) p q = c i j * X i p * Y j q := by
    rw [he, hu i j, hv i j]
    unfold X Y c
    ring
  have h0 : c a a ≠ 0 := by
    intro hzero
    have hP0 : P (Matrix.single a a 1) = P 0 := by
      ext i j
      rw [hf, hzero, zero_mul, zero_mul, map_zero]; rfl
    have h1 := congrFun (congrFun (hp hP0) a) a
    simp at h1
  have ht (i j) : c a a * c i j = c i a * c a j := by
    by_cases hi : a = i
    · subst i; rfl
    by_cases hj : a = j
    · subst j; exact mul_comm _ _
    have hne := (h a a i j).not.mpr (not_or.mpr ⟨hi, hj⟩)
    apply rectangle_scale (X := X) (Y := Y) (hP _ (rectangle_rankOne a i j))
    · intro p q
      simp only [map_add, Matrix.add_apply, hf]
    · exact fun hxi => hne (.inl (hxi.trans (hx i a) (hr i a j)))
    · exact fun hyj => hne (.inr (hyj.trans (hy a j) (hc j a i)))
  refine ⟨fun p i => c i a * X i p, fun j q => c a j / c a a * Y j q, by_units P _ _ ?_⟩
  intro i j p q
  rw [hf]
  field_simp
  linear_combination X i p * Y j q * ht i j

/-- A linear bijection preserving the locus of rank at most one in both
directions is a left-right change of bases, possibly followed by transpose.
Surjectivity forces both factors to be nonsingular. -/
theorem rankOne_preserver [Nontrivial (Fin n)] (P : Mat →ₗ[ℂ] Mat)
    (hp : Function.Bijective P) (hP : ∀ A, RankOneCone (P A) ↔ RankOneCone A) :
    ∃ G H : Mat, G.det ≠ 0 ∧ H.det ≠ 0 ∧
      ((∀ A, P A = G * A * H) ∨ ∀ A, P A = (G * A * H)ᵀ) := by
  have hf (i j : Fin n) : ∃ x y : Vec, x ≠ 0 ∧ y ≠ 0 ∧
      ∀ p q, P (Matrix.single i j 1) p q = x p * y q := by
    apply RankOneCone.factor
    · apply (hP _).mpr
      intro a b c d
      by_cases h : i = a
      · by_cases h' : i = c
        · subst a; subst c; rw [mul_comm]
        · simp [single_apply, h']
      · simp [single_apply, h]
    · rw [← map_zero P, Ne, hp.1.eq_iff]
      exact fun h => one_ne_zero (by simpa using congrFun (congrFun h i) j : (1:ℂ) = 0)
  choose x y hx hy he using hf
  have h (i j k l) : (Aligned (x i j) (x k l) ∨ Aligned (y i j) (y k l)) ↔ i = k ∨ j = l := by
    rw [← sum_rankOne_iff (he i j) (he k l), ← map_add, hP, unit_sum_rankOne_iff]
  obtain ⟨a⟩ : Nonempty (Fin n) := inferInstance
  obtain ⟨B, hB⟩ := hp.2 1
  have hd (G H : Mat) (h : G * B * H = 1) : G.det ≠ 0 ∧ H.det ≠ 0 := by
    have hm := congrArg Matrix.det h
    rw [det_mul, det_mul, det_one] at hm
    exact ⟨fun he => by simp [he] at hm, fun he => by simp [he] at hm⟩
  rcases ruling (x a) (y a) (hx a) (hy a) (fun j l => (h a j a l).mpr (.inl rfl)) with hu | hv
  · obtain ⟨G, H, hgh⟩ := direct_form P hp.1 (fun A => (hP A).mpr) x y hx hy he h a hu
    obtain ⟨hg, hh⟩ := hd G H ((hgh B).symm.trans hB)
    exact ⟨G, H, hg, hh, .inl hgh⟩
  · let P' := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap.comp P
    have hinj : Function.Injective P' :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).injective.comp hp.1
    have hr (A) (hA : RankOneCone A) : RankOneCone (P' A) := by
      intro i j k l
      change P A j i * P A l k = P A l i * P A j k
      rw [(hP A).mpr hA j i l k, mul_comm]
    obtain ⟨G, H, hgh⟩ := direct_form P' hinj hr y x hy hx
      (fun i j p q => (he i j q p).trans (mul_comm _ _))
      (fun i j k l => or_comm.trans (h i j k l)) a hv
    have ht (A) : (P A)ᵀ = G * A * H := hgh A
    obtain ⟨hg, hh⟩ := hd G H (by rw [← ht, hB, transpose_one])
    exact ⟨G, H, hg, hh, .inr fun A => by rw [← ht, transpose_transpose]⟩

end
end UnionCorr.StripCone
