import StanleyConj.MacdonaldExistence
import StanleyConj.KernelIdentity
import StanleyConj.Inversion

/-!
# Existence and uniqueness of the Macdonald symmetric functions over `ℚ(q,t)`

This file proves Macdonald VI (4.7) over `ℚ(q,t)`: a family `P` satisfying `IsMacdonaldP macQ macT`
exists and is unique. It is the form of the theorem used by the rest of the library.

Existence: `macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis` (`KernelIdentity.lean`, the
kernel identity VI (3.12) for `r = 1` in coefficient form) gives
`macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d` for every `d`, and
`macdonald1995_vi_eq_4_7_existence_of_kernel_identity` (`MacdonaldExistence.lean`) turns it into a
family satisfying `IsMacdonaldP macQ macT`. Uniqueness: `macdonald1995_vi_eq_4_7_uniqueness`
(`MacdonaldUnique.lean`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (3.12),
p. 317, and (4.7), p. 322.
-/

namespace SymFun

/-- **Existence in Macdonald VI (4.7), p. 322,** over `ℚ(q,t)`: some family satisfies the
characterization `IsMacdonaldP macQ macT`. This is the printed statement. It follows from the
existence part of the book's proof (`macdonald1995_vi_eq_4_7_existence_of_kernel_identity`) and the
kernel identity of `KernelIdentity.lean`. -/
theorem macdonald1995_vi_eq_4_7_existence :
    ∃ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P :=
  macdonald1995_vi_eq_4_7_existence_of_kernel_identity fun _d μ hμ s hs =>
    macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis (fun _ hr => macQ_pow_ne_one hr) macT_ne_zero μ hμ s hs

/-- Existence and uniqueness of the Macdonald symmetric functions over `ℚ(q,t)` (Macdonald VI (4.7),
p. 322): exactly one family satisfies `IsMacdonaldP macQ macT`. This is the printed statement. It
combines `macdonald1995_vi_eq_4_7_existence` with `macdonald1995_vi_eq_4_7_uniqueness`. -/
theorem macdonald1995_vi_eq_4_7_exists_unique :
    ∃! P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  exact ⟨P, hP, fun P' hP' => macdonald1995_vi_eq_4_7_uniqueness hP' hP⟩

end SymFun
