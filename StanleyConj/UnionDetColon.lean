import StanleyConj.UnionYnDetColonN

/-!
# `DetColon n`, for the proof that `𝒦(Y_n) = 𝒦(𝒫)`

`detColon n` is `detColonN n` (`UnionYnDetColonN.lean`): for the generic `n × n` matrix `B` over
`ℂ` with `n ≥ 2`, if `det(B) · h ∈ F_{k+2}`, then `h ∈ F_k`, where `F_k = ∑_{c + 2d ≥ k} 𝔭^c det(B)^d`
(`Fk n k`) and `𝔭 = minorIdeal n` is the ideal of the minors of size `n − 1`. With
`ynClassEq_of_detColon` (`UnionYnClassDEP.lean`) it gives `YnClassEq n` for `n ≥ 3`, which is
Proposition 3.1 of `union_correspondence_note.tex`. The note deduces `DetColon n` from published
results on the symbolic powers of `𝔭`. The docstring of `DetColon` describes that deduction. The
Lean proof does not use those results and has no `sorry`.
-/

namespace UnionCorr

/-- **`DetColon n` for `n ≥ 2`**: for the generic `n × n` matrix `B`, `det(B) · h ∈ F_{k+2}` implies
`h ∈ F_k` for every `k`. It is `detColonN` (`UnionYnDetColonN.lean`), proved by highest weight
vectors for `GL_n × GL_n` with no `sorry`. -/
theorem detColon (n : ℕ) (hn : 2 ≤ n) : DetColon n :=
  detColonN n hn

end UnionCorr
