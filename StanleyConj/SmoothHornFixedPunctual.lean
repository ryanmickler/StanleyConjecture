import StanleyConj.SmoothHornFixedColumns

/-!
# Fixed charts at one ordinate

For §3, Lemma 5 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026),
the quotient of a chart fixed by abscissa scaling is graded by column.
In the punctual case, translating to the origin makes multiplication by
the ordinate nilpotent on each column, with nilpotence index bounded by
the column length. This identifies the translated ideal with the
monomial chart origin.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open MvPolynomial Module Isospectral Window.AidealAux

variable {ρ : YoungDiagram} {I : Ideal Plane}

/-- All points in the ordered spectrum of a fixed chart have abscissa
zero. The first column outside the rectangle has zero eigenspace. -/
theorem spectrum_zero_x {α : Type} [Fintype α] {P : α → Fin 2 → ℂ}
    (h : I.map doubleX.toRingEquiv.toRingHom = I) (b : MonomialBasisOf ρ I)
    (hs : HasOrderedSpectrum I P) (i : α) : P i 0 = 0 := by
  let := Module.Finite.of_basis b.basis
  let j := ρ.rowLen 0
  have he : ρ.colLen j = 0 := by
    by_contra! hh
    have hc := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hh)
    exact (lt_irrefl j) (YoungDiagram.mem_iff_lt_rowLen.mp hc)
  have hz := Submodule.finrank_eq_zero.mp ((doubling_finrank h b j).trans he)
  have hx := End.mem_eigenspace_iff.mpr (doubling_monomial h (0,j))
  rw [hz, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
  have heval := (hs.isNilpotent_eval_of_mem hx i).eq_zero
  simp [cellMono] at heval
  exact heval.1

/-- A globally nilpotent endomorphism kills vectors in an invariant
subspace after at most its dimension many applications. -/
theorem nilpotent_on_submodule {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (f : End ℂ M) (h : IsNilpotent f) (S : Submodule ℂ M)
    (hs : ∀ x ∈ S, f x ∈ S) {z : M} (hz : z ∈ S) :
    (f ^ finrank ℂ S) z = 0 := by
  have hn : IsNilpotent (f.restrict hs) := by
    obtain ⟨n,hn⟩ := h
    refine ⟨n, ?_⟩
    rw [End.pow_restrict]
    ext x
    simp [hn]
  have ha := LinearMap.aeval_self_charpoly (f.restrict hs)
  rw [hn.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X, End.pow_restrict] at ha
  exact congrArg Subtype.val (DFunLike.congr_fun ha ⟨z,hz⟩)

/-- If abscissa doubling preserves a punctual ideal at the origin, each
monomial beyond the given column length vanishes in the quotient. -/
theorem outside_mem_of_punctual {d : ℕ}
    (h : I.map doubleX.toRingEquiv.toRingHom = I) (b : MonomialBasisOf ρ I)
    (hs : HasOrderedSpectrum I (fun _ : Fin d => (0 : Fin 2 → ℂ)))
    {c : ℕ × ℕ} (hc : c ∉ ρ.cells) : cellMono c ∈ I := by
  let := hs.finite
  let y := Ideal.Quotient.mk I (X 1)
  let s := (Ideal.quotientEquivAlg I I doubleX h.symm)
  have hy : s y = y := by
    change Ideal.Quotient.mk I (scaleP ![2,1] (X 1)) = _
    simp [scaleP, y]
  let S := (doubling h).eigenspace (2^c.2)
  have hxy : Ideal.Quotient.mk I (X 0 ^ c.2) ∈ S := by
    apply End.mem_eigenspace_iff.mpr
    simpa [cellMono] using doubling_monomial h (0,c.2)
  have hyl : ∀ z ∈ S, y * z ∈ S := by
    intro z hz
    have he : s z = (2:ℂ)^c.2 • z := End.mem_eigenspace_iff.mp hz
    apply End.mem_eigenspace_iff.mpr
    change s (y*z) = _
    rw [map_mul, hy, he, mul_smul_comm]
  have hn : IsNilpotent y := by
    refine ⟨d, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    simpa [blockEquation] using hs.blockEquation_mem (X 1)
  let L := Algebra.lmul ℂ (Plane ⧸ I)
  have ht := nilpotent_on_submodule (L y) (hn.map L) S hyl hxy
  rw [show finrank ℂ S = ρ.colLen c.2 from doubling_finrank h b c.2, ← map_pow] at ht
  change y ^ ρ.colLen c.2 * Ideal.Quotient.mk I (X 0 ^ c.2) = 0 at ht
  have hle : ρ.colLen c.2 ≤ c.1 := by
    by_contra! he
    exact hc (YoungDiagram.mem_iff_lt_colLen.mpr he)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [cellMono, mul_comm, map_mul, map_pow]
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hle
  rw [he, pow_add, mul_comm _ (_^n), mul_assoc, ht, mul_zero]

/-- A punctual fixed ideal at the origin with the prescribed monomial
basis is the monomial ideal. Indeed all the border columns vanish. -/
theorem punctual_at_origin {d : ℕ}
    (h : I.map doubleX.toRingEquiv.toRingHom = I) (b : MonomialBasisOf ρ I)
    (hs : HasOrderedSpectrum I (fun _ : Fin d => (0 : Fin 2 → ℂ))) :
    I = pointIdeal ρ (0 : ChartVar ρ → ℂ) := by
  obtain ⟨z,⟨hz,hI⟩,-⟩ := chart_of_monomialBasis _ _ b
  have he : z = 0 := by
    funext ⟨⟨d,a,c⟩,hc⟩
    have hu := ChartBasis.dirVar_mul_mem hz c d
    have hm := outside_mem_of_punctual h b hs (c := step d c.val) hc
    rw [ChartBasis.cellMono_step] at hm
    rw [hI] at hu
    have hsub := I.sub_mem hm hu
    rw [sub_sub_cancel] at hsub
    have hq : ∑ i : Cell ρ, mulMat ρ z d i c • Ideal.Quotient.mk I (cellMono i.val) = 0 := by
      rw [← ChartBasis.mk_sum, Ideal.Quotient.eq_zero_iff_mem]
      simpa only [Algebra.smul_def, algebraMap_eq] using hsub
    have ha := Fintype.linearIndependent_iff.mp b.1 _ hq a
    rw [mulMat, dif_pos hc] at ha
    exact ha
  rw [← hI, he]

/-- Vertical translation and abscissa doubling commute as plane
substitutions, since the abscissa coordinate of the translation is zero. -/
theorem doubleX_translate {P : Fin 2 → ℂ} (hp : P 0 = 0) :
    doubleX.toRingEquiv.toRingHom.comp (planeTranslation P).toRingEquiv.toRingHom =
      (planeTranslation P).toRingEquiv.toRingHom.comp doubleX.toRingEquiv.toRingHom := by
  have he : doubleX.toAlgHom.comp (planeTranslation P).toAlgHom =
      (planeTranslation P).toAlgHom.comp doubleX.toAlgHom := by
    have hd : doubleX.toAlgHom = scaleP ![2,1] := rfl
    have ht : (planeTranslation P).toAlgHom =
        aeval (R := ℂ) (fun j => X j + C (P j)) := rfl
    rw [hd,ht]
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [scaleP,hp]
  exact RingHom.ext fun f => DFunLike.congr_fun he f

/-- Translating a punctual fixed chart back to the origin gives the
monomial ideal of that very chart. Its diagram is determined by
the dimensions of the abscissa eigenspaces, which translation preserves. -/
theorem translated_punctual {d : ℕ} {P : Fin 2 → ℂ} (hp : P 0 = 0)
    (h : I.map doubleX.toRingEquiv.toRingHom = I) (b : MonomialBasisOf ρ I)
    (hs : HasOrderedSpectrum I (fun _ : Fin d => P)) :
    I.map (planeTranslation P).toRingEquiv.toRingHom =
      pointIdeal ρ (0 : ChartVar ρ → ℂ) := by
  let J := I.map (planeTranslation P).toRingEquiv.toRingHom
  have hs' : HasOrderedSpectrum J (fun _ : Fin d => (0 : Fin 2 → ℂ)) :=
    hs.map_planeEquiv (planeTranslation P) (fun _ => eval_zero_planeTranslation P)
  have hj : J.map doubleX.toRingEquiv.toRingHom = J := by
    unfold J
    rw [Ideal.map_map, doubleX_translate hp, ← Ideal.map_map, h]
  let := hs'.finite
  obtain ⟨τ,b'⟩ := exists_monomialBasisOf J
  have hid : τ = ρ := by
    let e := (Ideal.quotientEquivAlg I J (planeTranslation P) rfl).toLinearEquiv
    have hc (x : Plane ⧸ I) : doubling hj (e x) = e (doubling h x) := by
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (Ideal.Quotient.mk J) (DFunLike.congr_fun (doubleX_translate hp) f)
    have hcol (j : ℕ) : τ.colLen j = ρ.colLen j := by
      have he : Submodule.map e.toLinearMap ((doubling h).eigenspace (2^j)) =
          (doubling hj).eigenspace (2^j) := by
        ext x
        obtain ⟨y,rfl⟩ := e.surjective x
        rw [End.mem_eigenspace_iff, hc, ← map_smul, e.injective.eq_iff,
          ← End.mem_eigenspace_iff]
        constructor
        · rintro ⟨w,hw,he⟩
          have he' := e.injective he
          exact he' ▸ hw
        · exact fun hy => ⟨y,hy,rfl⟩
      rw [← doubling_finrank hj b', ← doubling_finrank h b, (e.ofSubmodules _ _ he).finrank_eq]
    apply YoungDiagram.ext
    ext ⟨i,j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,hcol]
  subst τ
  exact punctual_at_origin hj b' hs'

/-- The cardinality of an ordered spectrum in a chart equals its
diagram size, even when some labels coincide. -/
theorem spectrum_card {α : Type} [Fintype α] {P : α → Fin 2 → ℂ}
    (hs : HasOrderedSpectrum I P) (b : MonomialBasisOf ρ I) :
    Fintype.card α = ρ.size := by
  rw [← hs.finrank_eq, Module.finrank_eq_card_basis b.basis, Fintype.card_coe]
  rfl

/-- At a punctual chart point the ordinate trace is the size times the
common ordinate. The constant matrix at the chart origin has zero diagonal,
so the linearized matrix gives the full trace. -/
theorem trace_y_punctual {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z)
    {d : ℕ} {P : Fin 2 → ℂ} (hs : HasOrderedSpectrum (pointIdeal ρ z) (fun _ : Fin d => P)) :
    Matrix.trace (WGA.tanMat ρ .y z) = ρ.size * P 1 := by
  have hdiag : Matrix.trace (WGA.tanMat ρ .y z) = Matrix.trace (mulMat ρ z .y) := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.diag_apply, WGA.tanMat_apply, mulMat]
    split
    · rfl
    · simp [step,Prod.ext_iff]
  have he := ((charpoly_eq_iff_trace_eq hz _).mp
    ((hasOrderedSpectrum_pointIdeal_iff hz _).mp hs)) (ChartBasis.dirVar .y)
  rw [ChartBasis.ev_dirVar] at he
  rw [hdiag, he]
  simp only [ChartBasis.dirVar, eval_X, Finset.sum_const, Finset.card_univ,
    spectrum_card hs (chart_monomialBasis _ _ hz).1, nsmul_eq_mul]

end UnionCorr.StanleySmooth.Horn
