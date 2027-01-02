import ActualFirstRawMIDPhysicalCore432
import ActualOldNativeSignedPhysicalFieldRead432
/-! Exact literal B7 actual first signed physical native stored map
declaration split. Same hard centered pivot fineSite(centerMID), same
actual signed orientation/permutation and negative predecessor.
No numerical raw likelihood or fitted read. This isolated graph must
not coimport the full original B7 declaring identical names. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
abbrev ActualFirstSignedChannel432:=ActualOldNativeSignedPhysicalChannel432

def actualFirstSignedSite432{K:ℕ+}(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):Paper.Lattice K:=
  fun j=>let i:=h.1.symm j
    if h.2 i then x i else -(x i)

variable (N:ℕ+)
def actualFirstSignedFineSiteAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2)):Paper.Lattice (N*2):=
  Paper.fineSite center+actualFirstSignedSite432 h (x-Paper.fineSite center)

def actualFirstSignedFineStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice (N*2)×Fin 4):Paper.Lattice (N*2)×Fin 4:=
  let y:=actualFirstSignedFineSiteAt432 N h center e.1
  let j:=h.1 e.2
  (if h.2 e.2 then y else y-Paper.unitStep j,j)

def actualFirstSignedFinePullFieldAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField (N*2)):Paper.GaugeField (N*2):=
  fun e=>if h.2 e.2 then U (actualFirstSignedFineStoredAt432 N h center e)
    else (U (actualFirstSignedFineStoredAt432 N h center e))⁻¹

local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)(h:ActualFirstSignedChannel432)

def actualFirstSignedFineNativeStored432(e:Link (N*2).val):Link (N*2).val:=
  let q:=actualFirstSignedFineStoredAt432 N h center (siteEquiv (N*2) cutF e.1,e.2)
  ((siteEquiv (N*2) cutF).symm q.1,q.2)


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFineNativeStored432
