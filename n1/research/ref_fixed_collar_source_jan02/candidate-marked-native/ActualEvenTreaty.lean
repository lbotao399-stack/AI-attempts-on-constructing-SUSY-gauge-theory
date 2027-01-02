import ActualEvenRig
import YM.CF.Vp929.Stage.Treaty
import YM.CF.Vp929.Grant.River
import YM.CF.Vp929.Grant.Lift
import YM.CF.Vp929.Stage.Spine
set_option autoImplicit false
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
variable {d : ℝ} {m n N B : Side} {U : Grasp V.U B d} {W : GivenX V U} (J : Robes N V W) (q : Chi)

open YM.CF.Scree.EvenSource
variable {J q} {A C' Pay h ρ f ff τ ag Cg x β : ℝ} (D : Treaty J q A C' Pay h ρ)
variable (w : Location (R:=R) B m n) (p p':BudgetPoint)
namespace Location
abbrev grossEven (t:ℝ)(F:Corr (mid n B)) :=
  EvenIncX primeU F.1 p' h t ∧ EvenDark primeU F.2 p' h t
end Location
variable {D w} (o:Pitching w D x)
namespace Pitching
abbrev baseEven (β:ℝ)(F:Corr (mid n B)):=
  Girt.EvenSource.BaseEven U w.G (input (V:=V) (w:=w) p' β F) w.coarse w.fine q J.d
lemma start_base_even {κs:ℝ}(F:Corr (mid n B))
    (hr:Location.grossEven (h:=h) p' κs F)(β:ℝ)(hb:β∈Year R x)
    {N0:ℕ}(g:w.Request V U W J q N0 x p p'):
    Nonempty (baseEven (w:=w) (J:=J) (q:=q) p' β F):=by
  let X:=input (w:=w) (V:=V) p' β F
  have ht:EvenLotR X h κs κs:=⟨hr.1,rfl,hr.2⟩
  exact rigEven V U W J q g.rocket w.fine g.roof X
    (g.statv β F 0 0 hb).sound w.count (wardEven (V.L.mood w.lag) ht)
end Pitching
end YM.CF.Py.Rate
