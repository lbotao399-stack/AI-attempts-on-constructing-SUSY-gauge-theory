import ActualOldPhysicalReadToken432
import ActualOldCumulativeWholeCompressionRead432

/-! Actual old later ordinary source: use the same native physical
read-token adapter as first, but the literal cumulative same-X
bank and true preceding stationary G. All fields on exact N-grid,
separate P1 and physical raw source, no new relative-gauge draw. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{I R FineCell CoarseCell:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

/-- All the same old raw/column/inherited/coarse role callbacks,
now for the actual cumulative occupied step, with earlier
stationary tensor bank pulled in its own physical coordinates. -/
def actualOldLaterHeldReadToken432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(Gin:ActualOrdinaryStationaryData N)(Gout:ActualOrdinaryStationaryData M)
    (wave:ℂ)(z:A.used→ℝ):
    ActualOrdinaryCumulativeHeldBundle N M (ActualOldPhysicalRead432 N.val M.val):=
  A.sameXAll hs s cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    (fun e=>[.column ((siteEquiv N A.cut).symm e.1,e.2)])
    (fun e=>[.incoming ((siteEquiv N A.cut).symm e.1,e.2)])
    (fun e=>[.coarse ((siteEquiv M cutC).symm e.1,e.2)])
    Gin Gout wave z

section StationaryRoles
variable {Read:Type}{agree:Read→Prop}
variable (G:ActualOrdinaryStationaryData N)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:ActualStationaryLink N→List Read)(a:ℝ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

/-- Actual frozen degree1 and degree2 tensor families, with all
signed channels and original color-Haar average at same labels. -/
def actualOldStationaryBankRoleAgreement432(stride:ℕ):
    ActualCountablePathReadAgreement432 (G.bank U cut r stride a)
      (G.bank V cut r stride a) agree:=
  (actualOldStationaryAveragedDegreeAgreement432 G.inc G.key1 G.decode1
    U V cut G.G1 r stride a hr).add
  (actualOldStationaryAveragedDegreeAgreement432 G.inc G.key2 G.decode2
    U V cut G.G2 r stride a hr)

def actualOldStationarySpinReindexAgreement432
    {B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (h:ActualCountablePathReadAgreement432 B B' agree)(f:SpinSite N→SpinSite N):
    ActualCountablePathReadAgreement432 (actualSpinPathReindex B f) (actualSpinPathReindex B' f)
      agree where
  shape i j:=h.shape (f i) (f j)
  sameLift i j p:=h.sameLift (f i) (f j) p
  sameReads i j p:=h.sameReads (f i) (f j) p
  sameWeight i j p:=h.sameWeight (f i) (f j) p
  coefficient i j p hp:=h.coefficient (f i) (f j) p hp

/-- Preceding output curvature bank is read at its own
old physical chart; earlier path endpoints pulled back only
after that exact centered field and read reindex. -/
def actualOldStationaryIncomingRoleAgreement432(s:ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432 (G.incomingBank s U cut r a)
      (G.incomingBank s V cut r a) agree:=by
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let U0:Paper.GaugeField N:=fun e=>U (e.1+c,e.2)
  let V0:Paper.GaugeField N:=fun e=>V (e.1+c,e.2)
  let r0:ActualStationaryLink N→List Read:=fun e=>r (e.1+c,e.2)
  have hr0:∀e,(∀b∈r0 e,agree b)→U0 e=V0 e:=fun e he=>hr (e.1+c,e.2) he
  exact actualOldStationarySpinReindexAgreement432
    (actualOldStationaryBankRoleAgreement432 G U0 V0 (cut-c) r0 a hr0 1)
    (fun i=>(i.1-c,i.2))
end StationaryRoles

end
end Step17Source.Occupied.Marked
