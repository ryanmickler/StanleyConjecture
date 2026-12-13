import StanleyConj.WGARegularLocal
import StacksFrontier.RingTheory.Smooth.RegularLocalRing.ClosedPointRegularity

/-!
# From a regular closed point to a smooth neighbourhood

The Stacks Project, *Commutative Algebra*, version ed88ff78, Lemma 10.140.2
([00TS](https://stacks.math.columbia.edu/tag/00TS)), gives equivalent
criteria at a maximal ideal of a finite type algebra over an algebraically
closed field. We use the implication (1) ⇒ (4) from the
[Axiom Math proof](https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/RingTheory/Smooth/RegularLocalRing/ClosedPointRegularity.lean#L719).
-/

namespace UnionCorr.WGA

/-- If the maximal ideal of the local ring at a closed point has a set
of generators of size equal to the dimension, some principal open
containing the point is smooth over the algebraically closed base field. -/
theorem stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds :
    stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local := by
  intro k S _ _ _ _ _ m _ d x hx hd
  have hS := Algebra.FiniteType.isNoetherianRing k S
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ hS
  exact ((Algebra.isSmoothAt_tfae_of_isAlgClosed (k := k) m (Localization.AtPrime m)).out 1 4).mp
    (Stacks00NQProof.regularLocalRing_of_parameters x hx hd)

end UnionCorr.WGA
