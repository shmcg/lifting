module

public import Lifting.FourBit.Rank

/-!
# Positive recovery on a 4 × 4 table

* `FourBit.Positive.balanced_step` uses the symmetric pairing at p = 199/100.
* `FourBit.Positive.positiveRecovery_strong` gives one expansion on all fibers.
* `FourBit.Positive.selectorGain_eq` computes the weight, and
  `gain_lt_selectorGain` compares it to the earlier four-bit weight.
* `FourBit.Positive.conical_lifting_strong` gives the corresponding lower
  bound on approximate nonnegative rank.

The original `step`, `positiveRecovery` and `conical_lifting` remain available.
-/
