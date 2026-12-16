/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base
@[expose] public section

namespace UAM
abbrev Lab (c : ℕ) := Fin (2^c)
abbrev Pair (c : ℕ) := Lab c × Lab c
end UAM
