import ActualOccupiedSmoothAuxiliaryColumn432

/-! Actual original native parent/root chart vs standard centered cell
Fourier coordinates. A physical Paper cut may be arbitrary. Translate
the fine coordinate by cutF+1−(L−1)/2 and the coarse by cutC+1.
Then the standard root L*y+c is the genuine native root L*y_native.
Gauge arguments and AP cuts are translated together. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualRepairCompatiblePair851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)

def actualCenteredFineShift (cut:Paper.Lattice N):Paper.Lattice N:=
  fun μ=>cut μ+1-(((L-1)/2:ℕ):ZMod N.val)
def actualCenteredCoarseShift (cut:Paper.Lattice M):Paper.Lattice M:=
  fun μ=>cut μ+1

def actualCenteredFineCoord (cut:Paper.Lattice N)(x:Paper.Lattice N):Paper.Lattice N:=
  x-actualCenteredFineShift N L cut
def actualCenteredCoarseCoord (cut:Paper.Lattice M)(x:Paper.Lattice M):Paper.Lattice M:=
  x-actualCenteredCoarseShift M cut

def actualCenteredFineField (cut:Paper.Lattice N)(U:Paper.GaugeField N):Paper.GaugeField N:=
  fun e=>U (e.1+actualCenteredFineShift N L cut,e.2)
def actualCenteredCoarseField (cut:Paper.Lattice M)(U:Paper.GaugeField M):Paper.GaugeField M:=
  fun e=>U (e.1+actualCenteredCoarseShift M cut,e.2)

def actualCenteredFineCut (cut:Paper.Lattice N):Paper.Lattice N:=
  cut-actualCenteredFineShift N L cut
def actualCenteredCoarseCut (cut:Paper.Lattice M):Paper.Lattice M:=
  cut-actualCenteredCoarseShift M cut

def actualCenteredFineRead (cut:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    Paper.Lattice N×Fin 4:=(e.1+actualCenteredFineShift N L cut,e.2)
def actualCenteredCoarseRead (cut:Paper.Lattice M)(e:Paper.Lattice M×Fin 4):
    Paper.Lattice M×Fin 4:=(e.1+actualCenteredCoarseShift M cut,e.2)

/-- Exact actual native fineCenter transformed into the standard
centered Fourier cell (for N=L*M). No independent displacement shift. -/
theorem actualCenteredRootFromNative (hL:0<L)(hn:N.val=L*M.val)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(y:Site M.val):
    actualCenteredFineCoord N L cutF
      (siteEquiv N cutF (fineCenter L hL hn y))=
      actualSmoothRoot L (actualCenteredCoarseCoord M cutC (siteEquiv M cutC y)):=by
  funext μ
  rw [site_apply,site_apply,finEquiv_cast,finEquiv_cast]
  simp only [actualCenteredFineCoord,actualCenteredCoarseCoord,
    actualCenteredFineShift,actualCenteredCoarseShift,Pi.sub_apply]
  rw [fineCenterCoord]
  have hy:((↑(coord y μ).val:ZMod M.val)+cutC μ+1-(cutC μ+1))=
      ((coord y μ).val:ZMod M.val):=by abel
  simp only [actualSmoothRoot,hy]
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (coord y μ).isLt]
  push_cast
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCenteredRootFromNative
