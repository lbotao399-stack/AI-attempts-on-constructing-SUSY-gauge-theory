import XuGap.TransportConclusion
import XuGap.TransportSectors

/-! Joint fixed-ray and moving-ray statements. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

def FullClaim : Prop := Claim ∧ oneProbe

theorem full : FullClaim := ⟨verified, from_probe⟩

#print axioms XuGap.LocalIndex.FullClaim
#print axioms XuGap.LocalIndex.full

end XuGap.LocalIndex
end
