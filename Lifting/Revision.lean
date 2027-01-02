import Lifting.Revision.HCEndpoint
import Lifting.Revision.Partition
import Lifting.Revision.CliqueEven
import Lifting.Revision.RootUpper

/-!
# Analytic recovery, strengthened results

* Theorem 5.7. `BaseLimit.sharp_exponent_one` and
  `BaseLimit.selector_exponent_one` give the strict threshold with unit cost.
* Proposition 7.11. `PartitionGap.separations` exhibits both gaps with a
  single error increment and at most twice the input length in labels.
* Theorem 8.6 and Corollary 8.7. `CliquePSD.common_even_exact` proves the
  even endpoint. `CliquePSD.rankUp_attained` and `CliquePSD.rankUp_curve`
  prove the full one-sided PSD rank tradeoff on odd cliques.
-/
