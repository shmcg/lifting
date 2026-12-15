module

public import Lifting.Lines.HostBounds
public import Lifting.Lines.GridBounds
public import Lifting.Lines.Unique
public import Lifting.Lines.Proposal

/-!
# Critical block sensitivity, End of Line and End of Potential Line

Start with `Lines.real_of_cbs` for the transfer, `Lines.Host.real_lower` for
the bounded-degree EOL family, and `Lines.Grid.sqrt_lower` and
`Lines.Grid.sqrt_upper` for the EOPL grid. The declarations are in the
namespace `Cslib.Communication.Lifting`.
-/
