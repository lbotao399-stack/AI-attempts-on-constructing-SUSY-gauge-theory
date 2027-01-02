import ActualEvenRiverBoth
import ActualEvenCorona
import YM.CF.Vp929.Grant.River
import YM.CF.Vp929.Grant.Trough
import YM.CF.Pso.Region
import YM.CF.Pso.Vox
import YM.CF.Hype.West
import YM.CF.Pith.Crown
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Py.SameTag
open YM.CF.Py YM.CF.Girt.EvenSource YM.CF.Stake.EvenSource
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
variable{N P B:Side}{S:StepData (Domain N B) (Domain P B)}{T: Tube SU.group S}{K:Teller SU.group}{G:Ratio (mid N B) (mid P B)}{R:Patch}{L:ChartRatio SU.group}
variable {d e η t z g A B':ℝ} {j k k' m n l:ℕ}
variable (V:Grace K R L)
open Lich.Muster Lor
open Jet Vol Rel
local notation "G5"=>SU.group
variable {x y0 β:ℝ}(pp:BudgetPoint){t₀ v v₁ p11 p22 p3 p4:ℝ}
local notation "SN"=> Site (Domain N B)
open Cascade
open Fief
open Yaw Pig
open Wray
open Lich.Muster Push.AbsoluteSums
open Iva Eire
local notation "ζ"=> (radiusB x)
open Trees Footprint Iva Eire
open Jade

variable {u Hh pK qK a γ vS dS kL w:ℝ}{r p i:ℕ}{X: GramM (mid N B)}{Y: GramM (mid P B)}{U:Grasp V.U B d}
open Oath Feu Feu.Corset Nor
variable (U:Grasp V.U B d)(W:GivenX V U)(s0:ℕ)(I:Stake.Isle)(v_:SheepP V U W I A k p s0)(e_:LocalRatio L) (t':1 < I.fine)
variable (q q':Chi)(u w' a h kL:ℝ)(h_:0 < A)(hw:0<a)(wS:scope_v a l R)(j_:l+100 ≤ j)(hL:6 ≤ k)(pL:2 ≤ p)(l0:5 ≤ l)(l1:l ≤18)
variable (hu:0 < kL)(wv:2*kL < firstRadius SU.group)(hx:h<d)(p0':0<u)(pv:u≤h)(M₀:ℕ)
variable (D_:Corset d q' kL (k+2) p)(Dμ m0 mC C C' wτ:ℝ)(Xc:SkyC k C)(hM:1 ≤ m0)(ha:1 ≤ mC)(Xp₀:SuitP k C')(Wol:0 ≤ wτ){κ0:ℝ}(Jp:PactH d kL (Xp₀.C*(R.L.val:ℝ)⁻¹^2) κ0 q' (k+2) p D_)
local notation "Sκ"=> a+2+2
local notation "Lφ"=> (a/4)
local notation "Zr"=> keyS (a+2+2) A 1 Xp₀.C l p k
local notation "Pδ"=> thermV (Sκ) m0 mC (a/4) Dμ Zr 2 Xc p l

variable (F:Pilot)(Z:Pluck R)(E₀:Tun I Z F ((tollE a)*100000))
variable (k₀ n₀:ℕ)(Hp Pav ρ:ℝ)(u0:Ket SU.Aux)
/-- Forget only the even sharp receiver, preserving all witnesses of the
    chosen paired trial block. No new estimate or geometry is selected. -/
lemma RiverWideBoth.neutral
    (P:RiverWideBoth (j:=j) (l:=l) (A:=A) V U W I q' a kL D_ C' Xp₀ Jp
      F Z q E₀ k₀ M₀ n₀ vS dS u Hp Pav ρ u0):
    RiverWide (j:=j) (l:=l) (A:=A) V U W I q' a kL D_ C' Xp₀ Jp
      F Z q E₀ k₀ M₀ n₀ vS dS u Hp Pav ρ:=by
  refine ⟨fun f g f' δ hf hg hf' hδ τ hr ag Cg ha hc J0=>?_⟩
  obtain ⟨J₁,hJ,F',S',H',Qh,Fκ,Xr,P₁,hF,hw,hS,hH,hQ,hκ,hX,hP,Qht,h⟩:=
    P.block f g f' δ hf hg hf' hδ τ hr ag Cg ha hc J0
  refine ⟨J₁,hJ,F',S',H',Qh,Fκ,Xr,P₁,hF,hw,hS,hH,hQ,hκ,hX,hP,Qht,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨pnd,hpos,hdeg,hx⟩:=hx
  refine ⟨pnd,hpos,hdeg,?_⟩
  intro N' P' S G T A0 E X Y hA hE hJoint P0 a₁ γ b t
  obtain ⟨M,Hm,PP,t',hR,hρ,hh,hi,ht,Jz,hhj⟩:=
    hx S G T A0 E X Y hA hE hJoint P0 b t
  refine ⟨M,Hm,PP,t',hR,hρ,hh,hi,ht,Jz,?_⟩
  intro s F0 F1 Q Wu
  obtain ⟨ha,hf,hgrant⟩:=hhj s F0 F1 Q Wu
  refine ⟨ha,hf,fun b P_=>?_⟩
  obtain ⟨hStage,fend,hCost,hNeutral,hEven⟩:=hgrant b
  exact ⟨hStage,fend,hCost,hNeutral P_⟩
end YM.CF.Py.SameTag
