import YM.CF.Stake.Exhibit
import YM.CF.Eire.Calm

/-! # The terms of the constructed step are neutral

`Exhibit.GroupD` is the concrete fluctuation step. All its factors are neutral, so each term is. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Stake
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
open Tye Lich
variable{N P B:Side}{S:StepData (Domain N B) (Domain P B)}{T: Tube SU.group S}{K:Teller SU.group}{G:Ratio (mid N B) (mid P B)}{R:Patch}{L:ChartRatio SU.group}
variable {d e η t z g b c A B':ℝ} {j k k' m n l:ℕ}
variable (V:Grace K R L)
open Lich.Muster Lor
open Jet Vol Rel
local notation "G5"=>SU.group
variable {x y β:ℝ}(p:BudgetPoint){t₀ v v₁ p1 p2 p3 p4:ℝ}
local notation "SN"=> Site (Domain N B)
open Cascade
open Fief
variable {X: Interest (mid N B)}{Y:Interest (mid P B)}{U: Grasp V.U B d}{W:GivenX V U}
variable (M: Sheep V U W G Y X k n A)
local notation "sN"=>mid N B
local notation "θo"=> Hest.Budget R.L R.odd_side Y.P.den X.P.den G Y.M K.j
local notation "Δ"=> shipA G U Y.M Y.P.den Y.I X.I
local notation "TΦ"=> (Thera.yet_one)
open Corne
variable {ρ α γ:ℝ}{F:Pilot}{Z:Pluck R}{P₁ P₂:BudgetPoint}
local notation "τ"=> (radiusB x)
open Girt Eire
variable {H₀: GramM (mid P B)}{H₁:GramM (mid N B)}{G₀:Scree.Loom (mid N B)}{G₁:Scree.Loom (mid P B)}{pK L':ℝ}{q q':Chi}{H:Muster G S x d T}
variable {V}
variable(Mk:Monk SU.group S)(A₀:Ids (mid N B))(T₁:Ids (mid P B))
variable{r:ℕ}
local notation "A'"=> ArchL
variable{M_:Sheep V U W G H₀.J H₁.J k n A}
variable (D_: BaseL U G H₀ G₀ G₁ q' pK)(u:Fend V H M_ Z F q H₀.p H₁.p γ α j l r)(L0: StageP V H H₀ H₁ U) (U_:∀ X: Support (Domain P B), Lend P B d X)(w':Hive.Vista U H₀.J.M H₀.J.P U_ k M_.q ((Fintype.card Play:ℝ)*L') M_.lot M_.tone)
local notation "Gv"=> ArchL D_ u.head.scaleP H
local notation "v'"=> ((H.post+90)*radiusB x)
local notation "r'"=> (Z.r2*radiusB x)
local notation "k''"=>Z.N1*radiusB x
local notation "T2"=> 20*radiusB x
local notation "L2"=> shotM H.vita (F.hat R x) H₀.beta
local notation "Θ"=> fun i:Words S=>vast (k:=(Z.N1*radiusB x)) H i
local notation "Zt"=> H.trot
local notation "Yt"=> H.room
theorem neutral_group (i : Eire.Troupe S r (Words S)) (C : Eire.Ride S) :
    Neutral ((GroupD Mk A₀ T₁ (H₁:=H₁) D_ u U_ w').blazon x H.post i C) := by
  refine Eire.Dress.neutral_blazon _ _ _ (Eire.Dress.still_song (GroupD Mk A₀ T₁ (H₁:=H₁) D_ u U_ w') w') (fun i j => ?_) (fun i j => ?_) i C
  · exact Neutral.mul (Neutral.hollow _) (Neutral.exp (neutral_boat _))
  · rcases j with j|j
    · exact Neutral.sub (Neutral.hollow _) Neutral.one
    · exact Neutral.sub (Neutral.mul (Neutral.hollow _) (Neutral.exp (neutral_boat _))) Neutral.one
end YM.CF.Stake
end
