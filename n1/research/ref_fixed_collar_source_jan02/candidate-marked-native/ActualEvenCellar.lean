import ActualEvenAdapt
import ActualEvenFume
import YM.CF.Vp929.Kinematic.Cellar
import YM.CF.Vp929.Kinematic.LatticeFieldEstimates
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief
open scoped Mew

open Wray Oath Feu Feu.Corset Nor Yaw Pig Oise Jade Plume Push.AbsoluteSums
open Trees Lich.Muster Jet
set_option linter.flexible false
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
open Eire Girt
open VolumeRate
variable {d:ℝ} {m n N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
variable {A C' Pay h ρ f ff ag Cg x β β' : ℝ} {D : Treaty J q A C' Pay h ρ} {c:Estimate}
variable {w:Location (R:=R) B m n} {p p' : BudgetPoint}
namespace Pitching
local notation "G5"=> SU.group
local notation "S'"=> w.step V
local notation "y"=> Scales.y SU.group R.L x
local notation "ι" => Scree.mid m B
local notation "η" => Scree.mid n B
local notation "z'" => (coming D.Z 105 5*radiusB x)
variable {o : Pitching w D x}
local notation "Bs" v:max F:max => base (q:=q) (J:=J) (w:=w) p' v F
local notation "Ys" β:max F:max=> Pitching.input (V:=V) (w:=w) p' β F
local notation "Xs" β:max => Pitching.start (V:=V) (w:=w) p β
local notation "A'"=> o.muster
local notation "P'"=> D.pilot
local notation "Up" v:max=> (tint_z o.muster v)
local notation "Jq"=> (w.Φ (V:=V))

namespace Cellar
variable {N0:ℕ}(Z:Cellar N0 o p p' c f ag Cg)
local notation "H"=> Z.toLid
open Lilt YM.CF.Jade.EvenSource
variable {F:Corr (mid n B)}{X:Pilot}
variable (t:Troupe S' (coming D.Z 105 5*radiusB x) (Words S'))(P0:Ride S')
local notation "M'"=> Stilo.bay P0
local notation "FV"=> (cook S' t.toLeft).flags
local notation "Φ₀"=> Rue.litres p.threshold M' FV
local notation "Ω"=> Cord S'
local notation "BE" β:max F:max=>baseEven (q:=q) (J:=J) (w:=w) p' β F
local notation "Bs" β:max F:max=>base (q:=q) (J:=J) (w:=w) p' β F

-- Original StageP is literally only the two scalar/geometric fields,
-- beta and BudgetPoint; the correction board is not among them.
lemma stageEven(hb:β∈Year R x):
    StageP V (o.tinted β) (Ys β F) (Xs β) U:=by
  let q:=(Z.full β hb 0 (Location.gross_zero p' D _ H.start)).stage
  exact ⟨q.fi,q.foil,q.iPath,q.oPath,q.wC,q.fC,q.wc,q.heat⟩

abbrev regionEven (_:ℝ)(hv:fends p p' o β X)(Lx:BE β F) :=
  loamEven V X D.Z (X:=Xs β) (Y:=Ys β F) o.SheepR o.bags o.vista hv Lx t P0

lemma songEvenReal (hb:β∈Year R x)(hv:fends p p' o β X)(Lx:BE β F)
    (hp:PondP V X x J.k J.d 105 5 (6+2))(S_:Ω)
    (p_:Plume.Fairy S' (X.hat R x) S_)(a b:Orbit ι)
    (pa:a.1∈Φ₀)(pb:b.1∈Φ₀)(he:Agrees M' a.1 b.1)
    (g:Set.EqOn a.2 b.2 M')(e:FV⊆M'):
    regionEven t P0 f hv Lx a S_=regionEven t P0 f hv Lx b S_:=by
  exact YM.CF.Jade.EvenSource.songEven V X D.Z (X:=Xs β) (Y:=Ys β F)
    o.SheepR o.bags o.vista hv Lx (stageEven Z hb) J.n J.n J.roomX
    Z.request.rocket.paid Z.request.roof Z.scaleB D.room J.hr J.ht J.hv hp t P0
    S_ p_ a.2 b.2 a.1 b.1 pa pb he g e

lemma resetEvenReal(hb:β∈Year R x)(hv:fends p p' o β X)(Lx:BE β F)
    (hp:PondP V X x J.k J.d 105 5 (6+2))(S_:Ω)
    (p_:Fairy S' (X.hat R x) S_)(a:Orbit ι):
    regionEven t P0 f hv Lx a (yearT S_ M')=regionEven t P0 f hv Lx a S_:=by
  have e:X.hat R x>0:=mul_pos X.high (Scales.pos ..)
  exact Lilt.adaptEven V X D.Z (X:=Xs β) (Y:=Ys β F)
    o.SheepR o.bags o.vista hv Lx (stageEven Z hb) J.n J.n J.roomX
    Z.request.rocket.paid Z.request.roof Z.scaleB D.room J.hr J.ht J.hv hp t P0
    (dB':=X.hat R x) a S_ p_ (fun i _=>(pi_norm_le_iff_of_nonneg e.le).1 p_ _) e.le le_rfl

lemma allEvenReal_m (hb:β∈Year R x)(hv:fends p p' o β D.pilot)(Lx:BE β F)
    {E:Type}[MeasurableSpace E](u:E→{s:Ω //Plume.Fairy S' (D.pilot.hat R x) s})
    (hs:Measurable u)(a:E→Orbit ι)(q:Measurable a):
    Measurable fun i=>regionEven t P0 f hv Lx (a i) (u i):=by
  -- The BoldB witness is only the geometry of Cay, tube and Muster,
  -- not the correction's neutrality or coefficient bounds.
  obtain ⟨b,e⟩:=(Z.full β hb 0 (Location.gross_zero p' D _ H.start)).cost.bold
  exact YM.CF.Jade.EvenSource.allEven_m V D.pilot (X:=Xs β) (Y:=Ys β F)
    D.Z o.SheepR o.bags o.vista hv Lx (stageEven Z hb) J.n J.n J.roomX
    Z.request.rocket.paid Z.request.roof Z.scaleB (by decide) D.room J.hr J.ht J.hv
    Z.master_pond t P0 e u hs a q
end Cellar
end Pitching
end YM.CF.Py.Rate
