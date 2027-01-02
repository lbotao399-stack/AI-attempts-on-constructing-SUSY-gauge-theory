import ActualNativeFieldPaperReindex432
import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.Tactic

/-! Exact original multiplicative Paper/native face read,
independent of later old owner magnitude. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeGroupSourceFace432 (cut:Paper.Lattice N)(U:Paper.GaugeField N)
    (x:Site N.val)(i j:Fin 4):
    plaquetteGroup (sourceConfig N cut U) x i j=
      sourceLink (Paper.plaquette U (siteEquiv N cut x) i j):=by
  let e:=HeldHaar.ownerSourceMulEquiv
  change plaquetteGroup (sourceConfig N cut U) x i j=e (Paper.plaquette U (siteEquiv N cut x) i j)
  simp only [plaquetteGroup,Paper.plaquette,sourceConfig,advance_equal]
  simp only [← e.map_inv,← e.map_mul,mul_inv_rev,mul_assoc]


end Step17Source.Occupied.Marked
