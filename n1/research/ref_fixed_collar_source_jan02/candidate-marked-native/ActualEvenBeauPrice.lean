import ActualEvenIoneHead
import ActualEvenPhaseReceipts
import YM.CF.Song.Shape
import YM.CF.Song.Beat
import YM.CF.Beau.Merc
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Beau.EvenSource
open YM.CF.Beau YM.CF.Ione.EvenSource YM.CF.Scree.EvenSource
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
open Jet Yaw Nor Prism Font Push.AbsoluteSums Wray
variable{n:Side} {P: BudgetPoint}{x y a b h c d:ℝ}{k' m:ℕ}
local notation "DN"=>tangD n
local notation "E'"=>SU.group
variable {X D Y Z:Support (More n)}{U:Pane n}
local notation "Ink" n=> Hake.Raid (Dwell n)
open Next.Foundations Push.Local AnalyticBridge.VerifiedReset Vow Rue
open Ione
local notation "N"=> P.order
local notation "Xo"=>Skye.Seat n
open Ione Larch
open Taxi Geo RG.PathData Next.Scheduling UVNext.PricedKernels Work.F03 WilsonStartup
local notation "Hz"=> Scree.Hub n
open Trees
open Salt
open Push.BetaTransport Reef
variable(P:BudgetPoint)(R:PathData SU.group){q:Clip}{σ C Λ:ℝ}(p:R.Bounds q σ C Λ)(A Γ:ℝ)(D': DayT P.order Γ)(DA: OriK P.order A)(hc:0≤Γ)(ha:0≤ A)(hw:Decent q P)(hp:Geo.Width P q σ)(hn:60 <(More n).val)
local notation "Rd"=> (P.supportExponent+1+1)
variable (T:Ids n)(hv:1 ≤ h)(hL:(P.supportExponent+1+1)/(P.B:ℝ)≤σ/8)(h6:6 ≤ P.B)(r: Rare R) (E: RegBudget n)(sL:ℕ)(p0:IncX Utrue E P h x)
local notation "T'"=> caw P sL E
local notation "T0"=>can_V P sL E
local notation "u'"=> lureC (realH T')
local notation "ER"=> Coil T' + lite_b n P R q u'+ lit_P n P R q u'
local notation "Ω"=>voids T'- ΘK T P R q u'
local notation "γ"=> rate_μ P q σ C Γ u'
local notation "uL"=>belt_K P sL Γ*x+ γ
local notation "Rb"=> rate_b P q σ C A u'
local notation "Rh"=> rate_h P q σ C A u'
local notation "ε"=>fee_l P Γ*x+Rb+Rh
-- Auth log pressure.Theorem bend Φ all.X poles.AMB. full A=abs.Bl.No losses. verify.Lane.
local notation "Eh"=> (T0+writ_E ER)
local notation "dQ"=> (writ_K Ω)
local notation "Ts"=> Sweep n
local notation "Up"=> (uL+tray_H P.order * uL)
open Iva Lilt
lemma cryPhasePlus(E:RegBudget n): cry_H (fun i V=>phasePlus (E i V))=cry_H E:=by
 funext i V
 apply pimp_Q
 intro K
 change crumb (wage_Q 0 (phasePlus (E i V))).val K=crumb (wage_Q 0 (E i V)).val K
 rw [price_X,price_X]
 split
 next hk=>
   have he:K=∅:=Finset.card_eq_zero.mp hk
   rw [he,phasePlus_kept]
   simp [phaseWeight]
 next _=>rfl

lemma priceEvenQ(E:RegBudget n)(p0:EvenIncX Utrue E P h x)(hh:0≤h):
    EvenIncX Utrue (head_L E) P h x ∧ IncX Utrue (cry_H E) P h x:=by
 obtain ⟨X,a,h'⟩:=p0.weight
 refine ⟨⟨⟨X,fun i=>headEvenPrice P (a i),h'⟩,?_⟩,?_⟩
 · intro s v U u i j
   change blind_E _=_
   rw [p0.face s v _ u]
   exact sanct_E ..
 have hn:=p0.projectNeutral hh
 have hx:= (Beau.price_Q P (fun i V=>phasePlus (E i V)) hn).2
 rwa [cryPhasePlus] at hx
end YM.CF.Beau.EvenSource
