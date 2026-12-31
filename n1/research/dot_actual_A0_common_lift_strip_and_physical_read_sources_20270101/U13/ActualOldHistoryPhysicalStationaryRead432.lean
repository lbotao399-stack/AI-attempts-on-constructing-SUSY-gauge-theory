import ActualOldHistoryPhysicalStationary432
import ActualOldStationaryDegreePathReadAgreement432

/-! Actual fixed measured stationary G1/G2 history source for
the chosen symmetric kernel's numerical read. The actual
old own chart is translated once: old(e)=current(e+c),
old cut=cut−c, endpoints old i=i−c. Color Haar and true H
channel and actual AP restoration are the existing degree
bank. No new measured coefficient or changed history.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}

def ActualOldHistoryPhysicalStationary432.bankRead
    (G:ActualOldHistoryPhysicalStationary432 N)
    (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e):
    ActualCountablePathReadAgreement432 (G.bank U cut r stride a)
      (G.bank V cut r stride a) agree:=
  (actualOldStationaryAveragedDegreeAgreement432 G.inc G.key1 G.decode1 U V cut G.G1 r stride a hr).add
    (actualOldStationaryAveragedDegreeAgreement432 G.inc G.key2 G.decode2 U V cut G.G2 r stride a hr)

def actualOldHistoryStationaryReindexRead432
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (H:ActualCountablePathReadAgreement432 A B agree)(f:SpinSite N→SpinSite N):
    ActualCountablePathReadAgreement432
      (actualOldHistoryStationaryReindex432 A f)
      (actualOldHistoryStationaryReindex432 B f) agree where
  shape i j:=H.shape (f i) (f j)
  sameLift i j p:=H.sameLift _ _ p
  sameReads i j p:=H.sameReads _ _ p
  sameWeight i j p:=H.sameWeight _ _ p
  coefficient i j p hp:=H.coefficient _ _ p hp

def ActualOldHistoryPhysicalStationary432.incomingRead
    (G:ActualOldHistoryPhysicalStationary432 N)(s:ActualSmoothOccupiedStep)
    (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(a:ℝ)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e):
    ActualCountablePathReadAgreement432 (G.incomingBank s U cut r a)
      (G.incomingBank s V cut r a) agree:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let U0:Paper.GaugeField N:=fun e=>U (e.1+c,e.2)
  let V0:Paper.GaugeField N:=fun e=>V (e.1+c,e.2)
  let r0:ActualStationaryLink N→List Read:=fun e=>r (e.1+c,e.2)
  actualOldHistoryStationaryReindexRead432
    (G.bankRead U0 V0 (cut-c) r0 1 a (fun e he=>hr (e.1+c,e.2) he))
    (fun i=>(i.1-c,i.2))

end Step17Source.Occupied.Marked
