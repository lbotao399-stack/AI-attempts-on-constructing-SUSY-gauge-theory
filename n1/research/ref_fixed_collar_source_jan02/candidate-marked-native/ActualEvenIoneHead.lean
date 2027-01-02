import ActualEvenPhaseReceipts
import YM.CF.Mica.Near
import YM.CF.Mica.Leg
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Ione.EvenSource
open YM.CF.Ione YM.CF.Scree.EvenSource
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
variable {X D Y Z:Support (More n)}
open Vow Salt
variable (P:BudgetPoint)(s:Sweep n)
local notation "Ta"=> actY s
local notation "HQ"=> (hail_Q s).val
local notation "Φg"=> (Finset (Dwell n))
open Vow Larch
variable {F G:InkD n}{X Y: Scree.Hub n}
lemma headEvenPrice (p:EvenPressB P X F h a): EvenPressB P X (blind_E ∘ F) h a:=by
 obtain ⟨x,v,t,j,⟨G,u,T,w⟩⟩:=p; refine ⟨fun i j p=>congrArg blind_E (x _ _ p),fun i=>?_,t.sub ((peek_P 0).measurable.comp t),fun i v=>?_,⟨G,u,fun i p j=>?_,w⟩⟩ -- Flour.sub via sub_eq
 · simp only [Function.comp_apply,blind_E,sub_eq_add_neg]; apply (v i).add; have hp: -(wage_Q 0 (F i)).val=(-1:ℝ) • (wage_Q 0 (F i)).val:=by rw [neg_smul,one_smul]
   change Flour _ (-(wage_Q 0 (F i)).val); rw [hp]; exact (worthS 0 _ _ (v i)).rsmul _ -- tune placeholders
 · simp only [Function.comp_apply,j]; exact sanct_E ..
  -- opacity
 · simp only [Function.comp_apply,shelter_Q]; split; exact hail (by rw [norm_zero]; exact u j); exact T i p j -- indentation

end YM.CF.Ione.EvenSource
