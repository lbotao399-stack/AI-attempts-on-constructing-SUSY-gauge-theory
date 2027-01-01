import ActualOldHistorySymmetricCompressionBorelAssembly432

/-! Actual history Wick primitive and coarse graph Borel
assembly, all from the SAME certified old compression.
Each coefficient retains the full physical path label,
then the selected finite keep only restricts it. No
Borel claim on arbitrary moving structural decisions. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]

structure ActualOldHistorySymWickBorel432 (N M:ℕ+) (Read Z:Type) [MeasurableSpace Z] where
  Pplus J Pminus P Pc M0 Mc:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read
  Ep:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite N) Read
  Eh:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read

def ActualOldHistorySymWickBorel432.bank (W:ActualOldHistorySymWickBorel432 N M Read Z)(z:Z):
    ActualPhysicalWickPrimitiveBank N M Read:=
  ⟨W.Pplus.bank z,W.J.bank z,W.Pminus.bank z,W.P.bank z,W.Pc.bank z,
    W.M0.bank z,W.Mc.bank z,W.Ep.bank z,W.Eh.bank z⟩

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X Vs:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hX:∀e,Measurable(fun z=>X z e))(hVs:∀e,Measurable(fun z=>Vs z e))
variable (hU:∀e,Measurable(fun z=>Ustar z e))
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
variable (wave:Z→ℂ)(hw:Measurable wave)
variable (z0:Z)

local notation "S0"=>actualOldHistoryCurrentSmoothBorel432 X hX s cutF rX 1 a z0
local notation "P0"=>actualOldHistorySymProjectionBorel432 X hX hs cutF rX 1 a η K z0
local notation "H0"=>actualOldHistorySymProjectionBorel432 Ustar hU (hs++[s]) cutC rC s.L a η K z0
local notation "B0"=>actualOldHistorySymBorelCurrentB432 hs X hX cutF η K a rX Gin z0

/-- Inv is the same literal grouped residual from
ActualOldHistorySymBorelCompressionResolvent432 at contour0.
It is not an independent fitted or effective inverse. -/
variable (Inv:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)
local notation "KT0"=>ActualOldFixedPathBorel432.KT S0 P0 B0 H0 Inv wave hw

def actualOldHistorySymWickRawBorel432:ActualOldHistorySymWickBorel432 N M Read Z:=
  let M0:=ActualOldFixedPathBorel432.internal S0 B0 KT0 wave hw
  ⟨ActualOldFixedPathBorel432.constant actualColorPlusBlock,
   ActualOldFixedPathBorel432.constant actualColorJBlock,
   ActualOldFixedPathBorel432.constant actualColorMinusBlock,P0,
   (ActualOldFixedPathBorel432.constant ActualCountableColorPath.one).add
       (P0.scale (fun _=>-1) measurable_const),M0,
   (ActualOldFixedPathBorel432.constant ActualCountableColorPath.one).add
       (M0.scale (fun _=>-1) measurable_const),
   ActualOldFixedPathBorel432.particleEnd S0 KT0 wave hw,
   ActualOldFixedPathBorel432.holeEnd S0 B0 H0 KT0 wave hw⟩

local notation "Raw"=>actualOldHistorySymWickRawBorel432 hs s X Ustar hX hU cutF cutC η K a rX rC Gin wave hw z0 Inv
variable (InvFlat:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)
local notation "Flat"=>actualOldHistorySymWickRawBorel432 hs s (fun _ _=>1) (fun _ _=>1)
    (fun _=>measurable_const) (fun _=>measurable_const) cutF cutC η K a rX rC
    (Gin.scale (fun _=>0) measurable_const) (fun _=>0) measurable_const z0 InvFlat

/-- The explicit path association between complete raw and
literal zero-wave flat Wick banks is the corresponding
actualOldHistoryParticleBetweenIso432/HoleBetweenIso432
at z0, by structural recursion. It must be retained at
all charts; no arbitrary equality or deletion of flat zero labels. -/
def actualOldHistorySymWickSharpBorel432
    (ep:∀i j,(Raw).Ep.Path i j≃(Flat).Ep.Path i j)
    (eh:∀i j,(Raw).Eh.Path i j≃(Flat).Eh.Path i j):
    ActualOldHistorySymWickBorel432 N M Read Z:=
  let P1:=actualOldHistorySymProjectionBorel432 Vs hVs hs cutF rVs 1 a η K z0
  {(Raw) with
    P:=P1
    Pc:=(ActualOldFixedPathBorel432.constant ActualCountableColorPath.one).add
      (P1.scale (fun _=>-1) measurable_const)
    Ep:=(actualOldHistoryParticleEndBorel432 X hX hs s cutF rX a z0).add
      (ActualOldFixedPathBorel432.groupedEnd (Raw).Ep (Flat).Ep ep
        (fun i=>actualSmoothRoot s.L i.1) X hX rX a)
    Eh:=(actualOldHistoryHoleEndBorel432 X hX hs s cutF rX a z0).add
      (ActualOldFixedPathBorel432.groupedEnd (Raw).Eh (Flat).Eh eh Prod.fst X hX rX a)}

variable (Gout:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
def actualOldHistorySymGraphRawBorel432:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read:=
  (((KT0.right.mul (ActualOldFixedPathBorel432.AG S0 wave hw)).mul H0).scale
    (fun _=>-1) measurable_const).add
    ((ActualOldFixedPathBorel432.stationaryC Gout H0).scale (fun _=>-1) measurable_const)

local notation "Graph"=>actualOldHistorySymGraphRawBorel432 hs s X Ustar hX hU cutF cutC η K a rX rC
  Gin wave hw z0 Inv Gout
local notation "GraphFlat"=>actualOldHistorySymGraphRawBorel432 hs s (fun _ _=>1) (fun _ _=>1)
  (fun _=>measurable_const) (fun _=>measurable_const) cutF cutC η K a rX rC
    (Gin.scale (fun _=>0) measurable_const) (fun _=>0) measurable_const z0 InvFlat
    (Gout.scale (fun _=>0) measurable_const)

def actualOldHistorySymGraphBorel432
    (shape:∀i j,(Graph).Path i j≃(GraphFlat).Path i j):
    ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read:=
  ActualOldFixedPathBorel432.groupedOutputGraph Graph GraphFlat shape s.L Ustar hU rC a

/-- Last actual finite author color-entry selection.
Endpoints are decoded by the native author slot equivalence
only after all intermediate color matrices were grouped. -/
theorem actualOldHistorySymResolvedFiniteCoeffMeasurable432 {I J:ℕ+}
    (A:ActualOldFixedPathBorel432 Z (SpinSite I) (SpinSite J) Read)
    (keep:∀i j,Finset (A.Path i j))(i:Slot I)(j:Slot J)
    (p:keep (actualSpinSlotSplit I i).1 (actualSpinSlotSplit J j).1):
    Measurable(fun z=>(actualAuthorResolvedFinite (A.bank z) keep).coef i j p):=
  A.measurableCoeff (actualSpinSlotSplit I i).1 (actualSpinSlotSplit J j).1 p.val
    (actualSpinSlotSplit I i).2 (actualSpinSlotSplit J j).2

end Step17Source.Occupied.Marked
