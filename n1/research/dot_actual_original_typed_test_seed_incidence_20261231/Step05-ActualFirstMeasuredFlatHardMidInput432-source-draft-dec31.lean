import ActualFirstProtectedReferenceDQ432
import ActualFirstUncutHardMidGradientRebind432

/-! Measured reference dQ's actual raw hard physical unit color
direction on trivial field is literal two-half additive MID
cochain. No factor2,1/2 or extra physical T_a sign. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualFirstHardUnitMIDInput432
    (cutN:Paper.Lattice N)(q:FineCol N):ActualFrameInput N.val:=
  fun e=>
    let j:CoarseLink N:=(siteEquiv N cutN e.1.1,e.1.2)
    (if firstLink N j=q.1 ∧ e.2=q.2 then 1 else 0)+
    (if secondLink N j=q.1 ∧ e.2=q.2 then 1 else 0)

theorem actualFirstMeasuredFlatMIDInput432
    (cutN:Paper.Lattice N)(q:FineCol N):
    actualFirstMIDInputDerivative432 N cutN (Paper.trivialField (N*2)) q=
      actualFirstHardUnitMIDInput432 N cutN q:=by
  classical
  funext e
  unfold actualFirstMIDInputDerivative432 actualHardMidTangent
    actualFirstHardUnitMIDInput432
  have hOne:sourceLink (1:Paper.SU2)=1:=by
    change HeldHaar.ownerSourceMulEquiv 1=1
    exact map_one _
  simp only [Paper.trivialField,hOne,fund_one,inv_one,
    one_mul,mul_one,colorCoeff_add]
  split_ifs <;> simp_all [colorCoeff_basis]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMeasuredFlatMIDInput432
