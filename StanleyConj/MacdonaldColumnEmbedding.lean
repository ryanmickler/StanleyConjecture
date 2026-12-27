import StanleyConj.MacdonaldColumnSupport

/-!
# Transport of the column formula along embeddings of alphabets

The crossing and lowering operators commute with an injective renaming
of the letters. Permutations therefore fix each individual split of two
symmetric polynomials. The same transport for a proper subalphabet will
let us apply the full-alphabet lowering theorem to each block.
-/

noncomputable section
open Finset MvPolynomial
namespace SymFun.ColumnSplit

variable {m n : ℕ}

/-- Extend the injection of polynomial rings induced by e to their fraction fields. -/
def embed (e : Fin m ↪ Fin n) : Localized m →+* Localized n :=
  IsFractionRing.map (j := (rename (R := QQt) e).toRingHom) (rename_injective e e.injective)

/-- On polynomials the fraction field map is renaming. -/
theorem embed_apply (e : Fin m ↪ Fin n) (p : Alphabet m) :
    embed e (algebraMap (Alphabet m) (Localized m) p) =
      algebraMap (Alphabet n) (Localized n) (rename e p) := by
  unfold embed IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl

/-- A shift on the smaller alphabet shifts precisely the images of the
selected letters after renaming. -/
theorem shift_rename (e : Fin m ↪ Fin n) (S : Finset (Fin m)) (f : Alphabet m) :
    rename e (shiftOp macQ S f) = shiftOp macQ (S.map e) (rename e f) := by
  have h : (rename e).comp (shiftOp macQ S) =
      (shiftOp macQ (S.map e)).comp (rename e) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, shiftOp_X, rename_X, mem_map']
    split_ifs <;> simp
  exact congrArg (fun φ : Alphabet m →ₐ[QQt] Alphabet n => φ f) h

/-- Renaming the two blocks renames all their crossing factors. -/
theorem embed_crossing (e : Fin m ↪ Fin n) (J I : Finset (Fin m)) :
    embed e (crossing J I) = crossing (J.map e) (I.map e) := by
  simp only [crossing, map_prod, prod_map, map_div₀, embed_apply, map_sub, map_mul,
    rename_C, rename_X]

/-- Lowering on any block commutes with embedding the alphabet.
Reindex the shifts by their image subsets. -/
theorem embed_lower (e : Fin m ↪ Fin n) (B : Finset (Fin m)) (f : Alphabet m) :
    embed e (lower B f) = lower (B.map e) (rename e f) := by
  rw [lower, lower, map_div₀, embed_apply, map_prod, prod_map]
  simp only [rename_X]
  congr 1
  rw [sum_powerset, sum_powerset, card_map, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [powersetCard_map, sum_map, map_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, card_map, map_mul,
    embed_apply, embed_crossing, Finset.map_sdiff, rename_C, shift_rename]

/-- Every assignment is permutation invariant in the alphabet, even
before we know that all its denominators cancel. -/
theorem embed_split {f g : Alphabet n} (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    embed σ.toEmbedding (split f g j) = split f g j := by
  have hc (J : Finset (Fin n)) : Jᶜ.map σ.toEmbedding = (J.map σ.toEmbedding)ᶜ := by
    simp only [compl_eq_univ_sdiff, Finset.map_sdiff, map_univ_equiv]
  have h := Finset.sum_map (univ.powersetCard j)
    (Finset.mapEmbedding σ.toEmbedding).toEmbedding
    (fun J => crossing J Jᶜ * lower Jᶜ (shiftOp macQ J f) * lower J g)
  rw [← powersetCard_map, map_univ_equiv] at h
  rw [split, map_sum]
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun J _ => ?_
  simp only [map_mul, embed_crossing, embed_lower, rename_shiftOp, hc,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Equiv.coe_toEmbedding,
    hf σ, hg σ]

end SymFun.ColumnSplit
