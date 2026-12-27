import StanleyConj.MacdonaldColumnBlockRegular
import StanleyConj.MacdonaldColumnEqualHeight

/-!
# Each first-column assignment is a symmetric polynomial

Fix j before summing over subsets. The two lowered blocks in each term
are polynomial by `lower_block_regular`. One Vandermonde clears all the
crossings. The numerator is alternating since `embed_split` fixes the
whole sum at this j. Division by the Vandermonde thus gives a symmetric
polynomial. This proves existence of the finite expansion in the
definition of `IsCoefficient` for arbitrary ordered triples.
-/

noncomputable section
open Finset MvPolynomial YoungDiagram
namespace SymFun.ColumnSplit

variable {n : ℕ} {P : YoungDiagram → SymFun QQt}

/-- Multiplying a crossing by the Vandermonde gives the shifted
Vandermonde times the inverse internal power of t. -/
theorem vandermonde_mul_crossing (J : Finset (Fin n)) :
    algebraMap (Alphabet n) (Localized n) (vandermondeProd n QQt) * crossing J Jᶜ =
      algebraMap (Alphabet n) (Localized n)
        (C ((macT^(J.card.choose 2))⁻¹) * shiftOp macT J (vandermondeProd n QQt)) := by
  let ι := algebraMap (Alphabet n) (Localized n)
  have hv : ι (vandermondeProd n QQt) ≠ 0 := fun he => vandermondeProd_ne_zero
    (IsFractionRing.injective (Alphabet n) (Localized n) (he.trans (map_zero ι).symm))
  have ht : scalar n macT ^ (J.card.choose 2) ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero (scalar n)).mpr macT_ne_zero)
  rw [map_mul]
  change _ = scalar n ((macT^(J.card.choose 2))⁻¹) * _
  rw [map_inv₀, map_pow]
  apply mul_left_cancel₀ ht
  rw [mul_inv_cancel_left₀ ht, mul_left_comm, ← vandermonde_shift,
    mul_div_cancel₀ _ hv]

/-- A single Vandermonde clears the denominators at a fixed assignment
size, with a separate polynomial representative for each block. -/
theorem split_numerator (hp : IsMacdonaldP macQ macT P) (n : ℕ) (f g : SymFun QQt) (j : ℕ) :
    ∃ p : Alphabet n, algebraMap (Alphabet n) (Localized n) p =
      algebraMap (Alphabet n) (Localized n) (vandermondeProd n QQt) *
        split (toPoly n f) (toPoly n g) j := by
  have hf (J : Finset (Fin n)) := lower_block_regular hp (disjoint_compl_right (a := J)) f
  have hg (J : Finset (Fin n)) : ∃ p : Alphabet n,
      algebraMap (Alphabet n) (Localized n) p = lower J (toPoly n g) := by
    have h := lower_block_regular hp (disjoint_empty_left J) g
    rw [empty_shift] at h
    exact h
  choose F hF using hf
  choose G hG using hg
  refine ⟨∑ J ∈ (univ : Finset (Fin n)).powersetCard j,
    C ((macT^(J.card.choose 2))⁻¹) * shiftOp macT J (vandermondeProd n QQt) * F J * G J, ?_⟩
  rw [map_sum, split, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [map_mul, map_mul, hF, hG, ← vandermonde_mul_crossing]
  simp only [mul_assoc]

/-- After cancellation, each fixed-j sum belongs to the symmetric
polynomial ring in the n letters, for every n and both stable inputs. -/
theorem split_regular (hp : IsMacdonaldP macQ macT P) (n : ℕ) (f g : SymFun QQt) (j : ℕ) :
    ∃ p : Alphabet n, p.IsSymmetric ∧ algebraMap (Alphabet n) (Localized n) p =
      split (toPoly n f) (toPoly n g) j := by
  obtain ⟨p, h⟩ := split_numerator hp n f g j
  have ha : IsAntisymmetric p := by
    intro σ
    apply IsFractionRing.injective (Alphabet n) (Localized n)
    have he := embed_apply σ.toEmbedding p
    rw [Equiv.coe_toEmbedding] at he
    rw [← he, h, map_mul, embed_apply,
      embed_split (toPoly_isSymmetric _ _) (toPoly_isSymmetric _ _)]
    rw [Equiv.coe_toEmbedding, vandermondeProd_isAntisymmetric σ, map_zsmul,
      map_zsmul, h, smul_mul_assoc]
  obtain ⟨q, hq⟩ := vandermondeProd_dvd_of_isAntisymmetric (by norm_num) ha
  refine ⟨q, isSymmetric_of_isAntisymmetric_of_eq_mul ha hq, ?_⟩
  rw [hq, map_mul] at h
  apply mul_left_cancel₀ _ h
  exact fun he => vandermondeProd_ne_zero (IsFractionRing.injective (Alphabet n) (Localized n)
    (he.trans (map_zero _).symm))

/-- Every symmetric polynomial in a finite alphabet is the evaluation
of a stable function. A homogeneous lift is unnecessary here. -/
theorem stable_lift {p : Alphabet n} (hs : p.IsSymmetric) :
    ∃ f : SymFun QQt, toPoly n f = p := by
  obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := Fin n) (R := QQt) (n := n) (by simp) ⟨p, hs⟩
  refine ⟨eAlgHom n g, ?_⟩
  have h := congrArg (fun φ => φ g) (toPoly_comp_eAlgHom (F := QQt) n)
  simp only [AlgHom.comp_apply] at h
  rw [h, hg]
  rfl

/-- For every j the monic expansion exists and fixes a unique scalar.
No size, support, length or positivity hypothesis on the triple is needed. -/
theorem existsUnique_coefficient (hp : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) (j : ℕ) : ∃! v, IsCoefficient P μ ν lam j v := by
  obtain ⟨p, hs, h⟩ := split_regular hp lam.length
    (macJ macQ macT P μ) (macJ macQ macT P ν) j
  obtain ⟨f, rfl⟩ := stable_lift hs
  have hf := value_stable hp f lam
  rw [h] at hf
  exact ⟨_, hf, fun _ hv => IsCoefficient.unique hp hv hf⟩

/-- The first-column Macdonald coefficient G_{T,j} for a monic
Macdonald family. The proof parameter supplies existence. Uniqueness
makes the value independent of the polynomial and expansion witnesses. -/
def columnCoefficient (hp : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) (j : ℕ) : QQt :=
  (existsUnique_coefficient hp μ ν lam j).exists.choose

/-- The scalar function has the prescribed finite expansion at every j. -/
theorem columnCoefficient_spec (hp : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) (j : ℕ) :
    IsCoefficient P μ ν lam j (columnCoefficient hp μ ν lam j) :=
  (existsUnique_coefficient hp μ ν lam j).exists.choose_spec

variable {μ ν lam : YoungDiagram} {j : ℕ}

/-- A proposed physical specialization has the correct expansion
exactly when it equals the scalar G_{T,j}. -/
theorem isCoefficient_iff (hp : IsMacdonaldP macQ macT P) {v : QQt} :
    IsCoefficient P μ ν lam j v ↔ v = columnCoefficient hp μ ν lam j :=
  ⟨fun h => IsCoefficient.unique hp h (columnCoefficient_spec hp _ _ _ _),
    fun h => h.symm ▸ columnCoefficient_spec hp μ ν lam j⟩

/-- The scalar vanishes outside the sharp height interval. -/
theorem columnCoefficient_eq_zero_of_notMem (hp : IsMacdonaldP macQ macT P)
    (hj : j ∉ indices μ ν lam) : columnCoefficient hp μ ν lam j = 0 :=
  ((isCoefficient_iff hp).mp (coefficient_zero_outside hp hj)).symm

/-- The column coefficients sum to the Macdonald coefficient for every
ordered triple. No finite expansion witnesses are needed as input. -/
theorem sum_columnCoefficient (hp : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) :
    ∑ j ∈ indices μ ν lam, columnCoefficient hp μ ν lam j = macPair macQ macT P μ ν lam :=
  sum_indices hp fun j _ => columnCoefficient_spec hp μ ν lam j

end SymFun.ColumnSplit
