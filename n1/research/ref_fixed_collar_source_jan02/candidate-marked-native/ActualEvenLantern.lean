import ActualEvenTreaty
import ActualEvenGroup
import YM.CF.Vp929.Kinematic.Lantern
import YM.CF.Pso.Eris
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

namespace Lid
open YM.CF.Stake.EvenSource
variable (H:Lid o p p' f)
variable {N0:ℕ}(g:w.Request V U W J q N0 x p p')
variable {F:Corr (mid n B)}
local notation "BE" β:max F:max => baseEven (q:=q) (J:=J) (w:=w) p' β F
abbrev choiceEven (hb:β∈Year R x)(hF:Location.grossEven (h:=h) p' f F):BE β F :=
  Classical.choice (start_base_even (p:=p) (p':=p') F hF β hb g)
local notation "τ"=>radiusB x
variable (Mk:Monk SU.group S')(A₀:Ids (mid m B))(T₁:Ids (mid n B))
local notation "Rc" v:max => poleY Mk v y
local notation "Δ" => (o.muster.post+90)*radiusB x
abbrev groupTideEven (X:Pilot)(hv:fends p p' o β X)(Lx:BE β F):
    Eire.EvenSource.EvenDress w.G S' d z' (20*τ) (Rc β) (Ys β F)
      Δ (vast (k:=D.Z.N1*τ) A') :=
  GroupEven (H:=Up β) (Rc β) A₀ T₁ (H₁:=Xs β) Lx hv o.bags o.vista

lemma evenGroupBlocksZero (X:Pilot)(hv:fends p p' o β X)(Lx:BE β F)
    (L0:Bs β (0:Corr (mid n B)))(Aq:Stores S'):
    (groupTideEven Mk A₀ T₁ X hv Lx).blocks Aq=
       (groupTide Mk A₀ T₁ X hv L0).blocks Aq:=by
  apply Subtype.ext
  rfl

lemma evenGroupRareZero (X:Pilot)(hv:fends p p' o β X)(Lx:BE β F)
    (L0:Bs β (0:Corr (mid n B)))(Aq:Stores S')(O:Hos S' z'):
    (groupTideEven Mk A₀ T₁ X hv Lx).rare Aq O=
      (groupTide Mk A₀ T₁ X hv L0).rare Aq O:=by
  rfl
lemma evenGroupCoinZero (X:Pilot)(hv:fends p p' o β X)(Lx:BE β F)
    (L0:Bs β (0:Corr (mid n B)))(Aq:Stores S')(C:Words S'):
    (groupTideEven Mk A₀ T₁ X hv Lx).coin Aq C=
      (groupTide Mk A₀ T₁ X hv L0).coin Aq C:=by
  rfl

abbrev eyeEven (hF:Location.grossEven (h:=h) p' f F) :=
  groupTideEven Mk A₀ T₁ D.pilot (H.crew y H.living).1 (choiceEven H g H.living hF)

-- The analytic rare and coin factors have no dependence on the correction
-- source. Reuse the *actual zero-source lantern* fields, not its bodyL.
def lanternEven (z l:ℂ)(hF:Location.grossEven (h:=h) p' f F):
    Eire.EvenSource.EvenDress w.G S' d z' (20*τ) (Rc y) (Ys y F)
      Δ (vast (k:=D.Z.N1*τ) A') :=
  let L0:=H.lantern Mk A₀ T₁ z l (F:=0) (Location.gross_zero p' D _ H.start)
  { eyeEven H g Mk A₀ T₁ hF with
    rare:=L0.rare
    coin:=L0.coin
    rareP:=L0.rareP
    coinP:=L0.coinP }

-- Exactly the same raw chart data, not merely equivalent distributions:
-- Arch.val does not mention the corrective board F.
lemma evenBlocksZero (hF:Location.grossEven (h:=h) p' f F)(z l:ℂ)(Aq:Stores S'):
    (lanternEven H g Mk A₀ T₁ z l hF).blocks Aq=
      (H.lantern Mk A₀ T₁ z l (F:=0) (Location.gross_zero p' D _ H.start)).blocks Aq:=by
  apply Subtype.ext
  rfl

end Lid
end Pitching
end YM.CF.Py.Rate
