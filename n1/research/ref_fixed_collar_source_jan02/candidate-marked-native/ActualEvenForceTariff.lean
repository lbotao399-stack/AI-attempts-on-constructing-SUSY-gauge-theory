import ActualEvenDeterministicAssembly
import ActualEvenMixedRome
import ActualSameTagActualRome
import YM.CF.Hype.Tres
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.SameTag
open Function Filter RG Lattice Wilson Fief
open scoped Topology
/-- The exact extra two-sector force tariff retains the original fixed-L
size class. No numerical old selected chart is inferred. -/
lemma doubledPayClass {L:Side}{M:ℝ→ℝ}(h:sizeK L 1 M):
    sizeK L 1 (fun x=>2*M x) := h.scale 2
/-- The actual finite receipt arithmetic, with the half-ordered same-side
returns paid once for each tag. -/
lemma completeDirectForceBound {m a b p:ℝ}
    (hm:m≤p)(ha:a≤p/2)(hb:b≤p/2):
    m+a+b≤2*p:=by linarith
end YM.CF.Py.SameTag
