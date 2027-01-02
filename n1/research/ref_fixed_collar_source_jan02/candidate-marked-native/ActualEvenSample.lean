import ActualEvenTreaty
import ActualEvenLook
import ActualEvenCorona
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
variable (c:Estimate)
variable {D w} (o:Pitching w D x)
namespace Pitching
/-- The actual geometry/site grant of the existing neutral Sample is
    independent of F, slip and K. Only the BaseEven source is changed. -/
structure SampleEven (f ag Cg:ℝ)(β:ℝ)(F:Corr (mid n B)):Prop where
  statv : StatV V w.G (w.Φ (V:=V)) U W (start (V:=V) (w:=w) p β) (input (V:=V) (w:=w) p' β F) (V.L.charge w.lag) w.fee 1 x 2 6
  stage : StageP V (o.tinted β) (input (V:=V) (w:=w) p' β F) (start (V:=V) (w:=w) p β) U
  fire : fends p p' o β D.pilot
  b : Nonempty (baseEven (w:=w) (J:=J) (q:=q) p' β F)
  cost : SiteCost (j:=105) (l:=5) (X:=start (V:=V) (w:=w) p β) (Y:=input (V:=V) (w:=w) p' β F) V U W D.I q 1 J.d D.pilot D.Z q (o.tinted β) D.E J.k o.t h ag Cg (3*f) (c.Pc x) c.blips o.SheepR o.bags

/-- Reuse exactly the existing actual geometry, not the neutral BaseL
    source or neutral input coefficient. No new site-cost hypothesis. -/
lemma sampleEvenFromZero (β:ℝ)(F:Corr (mid n B))
    (s:Sample c p p' o f ag Cg β (0:Corr (mid n B)))
    (hr:Location.grossEven (h:=h) p' f F)
    (hb:β∈Year R x){N0:ℕ}(g:w.Request V U W J q N0 x p p'):
    SampleEven c p p' o f ag Cg β F:=by
  refine ⟨?_,?_,s.fire,Pitching.start_base_even p p' F hr β hb g,?_⟩
  · exact g.statv β F 0 0 hb
  · exact ⟨s.stage.fi,s.stage.foil,s.stage.iPath,s.stage.oPath,s.stage.wC,s.stage.fC,s.stage.wc,s.stage.heat⟩
  · exact ⟨s.cost.bold,s.cost.vote,s.cost.rent⟩

lemma fullGeometryEven (g0:o.Gains c p p' f ff ag Cg)(hf:0≤f)
    (β:ℝ)(hb:β∈Year R x)(F:Corr (mid n B))
    (hr:Location.grossEven (h:=h) p' f F)
    {N0:ℕ}(g:w.Request V U W J q N0 x p p'):
    SampleEven c p p' o f ag Cg β F:=by
  have z:=g0.full β hb (0:Corr (mid n B)) (Location.gross_zero p' D f hf)
  exact sampleEvenFromZero c p p' o β F z hr hb g
/-- The true charged-aware sharp producer interface.  Unlike the
    geometry transport above, neither LookEven nor CoronaEven follows
    from the old neutral sharp witness by definitional equality. -/
abbrev SmallPayEven (β:ℝ)(F:Corr (mid n B))
    (hf:fends p p' o β D.pilot)(κ:ℝ)(u0:Ket SU.Aux) :=
    ∀ A0:baseEven (w:=w) (q:=q) (J:=J) p' β F,
      let X:=start (V:=V) (w:=w) p β
      let Y:=input (V:=V) (w:=w) p' β F
      Oise.LookEven V (Xm:=X) (Xu:=Y) o.SheepR hf A0 o.bags o.vista o.Jz
        (c.F x) ((tolQ p).supportExponent+1) ∧
      YM.CF.Py.SameTag.CoronaEven (zv:=c.F x) V D.pilot D.Z o.SheepR
        (X:=X) (Y:=Y) hf A0 o.bags o.t o.vista D.D h C' κ D.X D.jp u0
        (c.H x) (Pay*gritY R.L.val) (c.small x) (c.Xr x) (c.Qh x) (c.Fκ x)

structure GainsEven (f ff ag Cg:ℝ)(u0:Ket SU.Aux):Prop where
  full : ∀ β∈Year R x,∀ F,Location.grossEven (h:=h) p' f F→
    SampleEven c p p' o f ag Cg β F
  sharp : ∀ β F,SampleEven c p p' o f ag Cg β F→
    Location.grossEven (h:=h) p' ff F→∀ hf:fends p p' o β D.pilot,
    SmallPayEven c p p' o β F hf ff u0
  cloth : o.SheepR.height=c.height
end Pitching
end YM.CF.Py.Rate
