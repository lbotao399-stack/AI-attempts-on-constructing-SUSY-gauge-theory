import ActualEvenLogPear
import YM.CF.Vow.Palm
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Vow.EvenSource
open YM.CF.Vow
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
variable{n:Side} {P: BudgetPoint}{x y a b h c d:ℝ}{k m:ℕ}
local notation "DN"=>tangD n
local notation "E'"=>SU.group
variable {X D Y Z:Support (More n)}{U:Pane n}
local notation "Ink" n=> Hake.Raid (Dwell n)
-- Spin off Δ reimbursement. natural translations kernel even. arbitrary AlgHom linear
open Salt Trees Ursell
variable (T:Sweep n) (X Y:Aura n)

local notation "Yc"=>moldA T
variable {F:Pax n}{K W:Cusp n} (C:Cipher n→ₐ[ℝ]Cipher n) (V:Orbit n)
variable (p:∀ i,F (moldA T i) (yellA T V)=C (F i V))
variable {Q:Aura n→ℝ} {d1 d2 d3:ℝ}{M:ℕ}(Pv:Ready Palot.stern M Q c d1 d2 d3)(t:1≤h)(P_:∀ i,EvenMedal P i.val ∅ (F i) h (Q i))(k_:0≤c)
include Pv t P_ k_
lemma spinsEven(m:ℕ):spinD P (Yc X) F m (yellA T V)= C (spinD P X F m V):=by
 by_cases x: visible P X.val (∅:Support _) V.1; swap; · exact (if_neg (mt (yarnV T V X 0).2 x)).trans (by rw [show spinD P X F m V=0 from if_neg x, map_zero]) -- tune
 let J(i k:ℕ):= V; rw [spiritEven (Yc X) _ _ _ Pv k_ ((yarnV T V X 0).1 x) m,spiritEven X V _ _ Pv k_ x]; all_goals first| exact P_| exact t|skip -- params
 let L:= C.toLinearMap.toContinuousLinearMap
 let A:=fun (s: Clusters (Aura n))=> sta F X m s V; obtain ⟨i,g,h⟩:=x; have hp:Summable A:=Summable.of_norm_bounded (glomM X Pv k_) (fun j=>by
    let K:=ponderEven X j t P_ m; unfold A; rw [K.same _ (i,V.2) h (fun _ _=>rfl)]; exact K.capF t _ g)
 let Y:= Equiv.sigmaCongrRight (fun m=> curlV T m)
 change _ = L (∑' (i:Clusters (Aura n)), A i); rw [←(L.hasSum hp.hasSum).tsum_eq] -- tune
 rw [← Y.tsum_eq]; exact tsum_congr fun s=> voyage T X C V p s.2
end YM.CF.Vow.EvenSource
