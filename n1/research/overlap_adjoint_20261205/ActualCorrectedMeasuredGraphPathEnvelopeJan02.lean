import ActualCorrectedBandPathEnvelopeJan02
import ActualExplicitStationaryMeasuredChronologyJan02

/-! Source-only actual explicit generated prior stationary
coefficient envelope, using its literal measured raw degree1/2
state, actual signed shortest routes and oriented rooted loops.
No old arbitrary canonical decoder or independent G fit.
The complete numerical lifted measured cap remains a real
source obligation. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open scoped BigOperators Matrix
variable {N:ℕ+}{Read:Type}

def actualExplicitDegreeEntryEnvelopeJan02
    (k:ℕ)(B:PhysicalRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let A:=actualExplicitCanonicalDegreeBank k B U r referenceCut currentCut stride a
  {A with coeff:=fun i j p c _=>
      ((∑colors:Fin k→Fin 3,∑e:Fin 3,‖B i j p.1 colors c e‖):ℂ)}

def actualExplicitPhysicalGraphEntryEnvelopeJan02
    (k:ℕ)(B:PhysicalRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let A:=fun (t:Paper.Lattice N)(h:ActualStationaryHChannel)=>
    (actualStationaryGraphChannelPush h t
      (actualExplicitDegreeEntryEnvelopeJan02 k B
        (actualStationaryHPullField h t U)
        (r∘actualStationaryHPositiveRead h t) referenceCut
        (actualOldSignedPhysicalPulledCut432 h t currentCut) stride a)).labelledEntryAbsJan02
  {Path i j:=Σ t:Paper.Lattice N,Σ h:ActualStationaryHChannel,(A t h).Path i j
   coeff i j p:=(1/((Fintype.card (Paper.Lattice N):ℂ)*
      (Fintype.card ActualStationaryHChannel:ℂ))) • (A p.1 p.2.1).coeff i j p.2.2
   lift i j p:=(A p.1 p.2.1).lift i j p.2.2
   reads i j p:=(A p.1 p.2.1).reads i j p.2.2
   weight i j p:=(A p.1 p.2.1).weight i j p.2.2
   weight_nonneg i j p:=(A p.1 p.2.1).weight_nonneg i j p.2.2}

def explicitGraphEntryEnvelopeJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  match G with
  | none=>ActualCountableColorPath.zero
  | some g=>
    (actualExplicitPhysicalGraphEntryEnvelopeJan02 1 (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a).add
      (actualExplicitPhysicalGraphEntryEnvelopeJan02 2 (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a)

def explicitIncomingGraphEntryEnvelopeJan02 (G:ExplicitGraphState N)
    (s:ActualSmoothOccupiedStep)(X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldU:Paper.GaugeField N:=fun e=>X (e.1+c,e.2)
  let oldRead:ActualStationaryLink N→List Read:=fun e=>r (e.1+c,e.2)
  let old:=explicitGraphEntryEnvelopeJan02 G oldU (cut-c) oldRead 1 a
  actualOldHistoryStationaryReindex432 old (fun i=>(i.1-c,i.2))

/-- Actual prior (1−P) G P. The negative projection sign
takes modulus within the separate explicit sum path label;
there is no cancellation of signed aggregate G or P. -/
def actualCorrectedHybridGraphEntryEnvelopeJan02
    (P G:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  (actualColorStationaryC G P).labelledEntryAbsJan02

end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
