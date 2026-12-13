import StanleyConj.WGAFlatT2
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Window germ note: Lemma 4.2 (ii) and (iii) without completions

Proves parts (ii) and (iii) of Lemma 4.2 of `window_germ_algebraic.tex` (version of 8 December 2026,
ours, unpublished, called the note below) by the route of Remark `rem:nocompl`, in the forms
`ReducedTransfer` and `NzdTransfer` (`WGAFlatDefs.lean`) used by the proof of Proposition 6.1. The
proof uses five lemmas of the Stacks Project in `WGAFlatStacks.lean` (Stacks Project,
version of 14 July 2026: Lemmas 10.106.3, 10.99.3, 10.140.2, 10.137.16, 10.163.7).
All five proofs apply Axiom Math’s Stacks results in the forms stated in `WGAFlatDefs`.

* `nzdTransfer : NzdTransfer` (`WGAFlatT1.lean`), from Stacks 00NQ and 00MG.
* `reducedTransfer : ReducedTransfer`, from `reducedTransfer_of_isAlgClosed` (`WGAFlatT2.lean`;
  Stacks 00NQ, 00MG, 00TS, 00TF, 033B) and the algebraic closedness of `ℂ` (Mathlib
  `Complex.isAlgClosed`, imported here only).
-/

namespace UnionCorr

namespace WGA

/- Proof (source). Window germ note, Lemma 4.2 (ii) and Remark `rem:nocompl`. The proof is
`reducedTransfer_of_isAlgClosed` (`WGAFlatT2.lean`, with its proof block), which uses the
algebraic closedness of $\mathbb C$ for the residue field $R/\mathfrak m_a = \mathbb C$ in Stacks
00TS. -/
/-- **Lemma 4.2 (ii)** of the window germ note, in the form used by Proposition 6.1
(`ReducedTransfer`): if `𝔧` is a radical ideal, `LocQuot 𝔠 b` is a regular local ring and the
classes of the `f_i(a, ·)` are linearly independent (`LinIndepMod`), then for
`𝔞 = sumIdeal 𝔧 𝔠 f` and `p = (a, b)`, `g^N ∈ 𝔞 ℂ[α ⊕ β]_p` implies `g ∈ 𝔞 ℂ[α ⊕ β]_p`, that is,
`B = ℂ[α ⊕ β]_p/𝔞` is reduced. -/
theorem reducedTransfer : ReducedTransfer :=
  reducedTransfer_of_isAlgClosed

end WGA

end UnionCorr
