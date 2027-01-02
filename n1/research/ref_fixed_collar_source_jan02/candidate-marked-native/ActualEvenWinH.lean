import ActualEvenDegreeTwo
import ActualSameTagKicks
import YM.CF.Oath.Kinks
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Oath.SameTag
open YM.CF.Oath
open Nor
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
variable {d e η t z g b c A B':ℝ} {j k k' m n l:ℕ}
variable (V:Grace K R L)
open Lich.Muster Lor
open Jet Vol Rel
local notation "G5"=>SU.group
variable {x y0 β:ℝ}(pp:BudgetPoint){t₀ v v₁ p11 p22 p3 p4:ℝ}
local notation "SN"=> Site (Domain N B)
open Cascade
open Fief
open Yaw Pig
open Lich.Muster Push.AbsoluteSums
open Iva Eire
open Wray Prism Font
open Eire.Dress Yaw PetalP Feu Feu.Corset Haro
variable {r K0:ℕ}{ι:Type}[Fintype ι][DecidableEq ι]{f c:Type}[Fintype f][LinearOrder f][Fintype c][LinearOrder c]
local notation "κ"=> (Scree.mid P B)
local notation "Kx"=> (Scree.mid N B)
local notation "hT"=> (LeanV f)
local notation "Zx"=> LeanV c
local notation "BF"=> (Eire.Ride S)
local notation "Fm"=> (LeanV (Single κ))
local notation "CM"=> (LeanV (Single Kx))
-- Exact resolve PH.Wick all shares.SupportX both senses. 
variable (p q: Single (mid P B))(Tg:Rill.Arch G t)(W: Meter TailB G t)(Y:Meter Grave G t)(g_: Odd G.count.val)(t':0<t)(kR:ℕ)
local notation "ρ"=> Support (Domain P B)
local notation "V'"=> Support (Domain N B)
local notation "PX" b:max a:max=> (twigExt (b,a))
local notation "β"=> bring t' Tg
local notation "Xm"=> cala G S g_ t t' W Y Tg kR
section
-- compress exact payload.Open endpoints retarget sym late.PA independent Ω. input record choices static.
variable (F':InkD (mid P B))(Zr:Rill.Arch G t)(PO:Scree.Hub (mid P B))(T_:Pane (mid P B))(O:Crowd (Site (Domain N B)))(Rt:Support (Domain N B))
abbrev crownM (Q:Eire.Ride S)(v:Prism.Rock (mid P B))(w:Prism.Rock (mid P B)):=∑ a:SU.Slot,∑ b:SU.Slot, frostM (S:=S) (v,a) (w,b) Tg Y t' kR Q (orbitPH (F' T_) (v,a) (w,b))
abbrev current (J:Finset ((Support (Domain P B))×(Support (Domain P B))))(X:Support (Domain P B))(Sx:Eire.Ride S):=∑ r∈hue_I X,∑ t∈hue_I X, ancient J F' W t' r t kR Sx Tg T_
local notation "Ω"=> (Stilo.beamH Rt)
local notation "Ax"=> perm_p (Wheat (camp PO.val.2))
local notation "ιX"=>Track (Ride S) (FC CM)
local notation "D"=> Dwell (mid P B)

def currentSame (tag:Bool)(J:Finset (Support (Domain P B)×Support (Domain P B))):ιX :=
  ∑ r∈hue_I PO.val.2,∑ s∈hue_I PO.val.2,
    ancientSame (S:=S) Tg W t' kR tag r s F' T_ Ω J

lemma camp_prod:
    camp PO.val.2=(univ:Finset Bool)×ˢ ((hue_I PO.val.2)×ˢ (univ:Finset SU.Slot)) := by
  ext ⟨tag,r,a⟩
  simp [camp,hue_I]

lemma chargedOpen (tag:Bool)(r s:Rock (mid P B)):
    (∑ p:SU.Slot,∑ q:SU.Slot,
      ranks [(tag,(r,p)),(tag,(s,q))] Ω
      ((1/2:ℂ)*portB (F' T_).val (tag,(r,p)) (tag,(s,q))) Xm) =
      ancientSame (S:=S) Tg W t' kR tag r s F' T_ Ω univ := by
  simp_rw [kicksSame]
  rw [ancientSame_source,Fintype.sum_prod_type]
  unfold pileSame lyTermSame lockSame
  simp_rw [Finset.sum_comm (s:=(univ:Finset SU.Slot))
    (t:=(univ:Finset (Support (Domain P B))))]
  rfl

lemma mixedOpen (r s:Rock (mid P B)):
    (∑ p:SU.Slot,∑ q:SU.Slot,
      ranks [(true,(r,p)),(false,(s,q))] Ω
      (orbitPH (F' T_) (r,p) (s,q)) Xm) =
      crownM (S:=S) Tg Y t' kR F' T_ Ω r s+
        ancient (S:=S) univ F' W t' r s kR Ω Tg T_ := by
  have hh:∑ a:SU.Slot,∑ b:SU.Slot,
      pileP (S:=S) (r,a) (s,b) Tg W t' kR (orbitPH (F' T_) (r,a) (s,b)) Ω=
        ancient (S:=S) univ F' W t' r s kR Ω Tg T_ := by
    unfold pileP
    rw [ancient,Fintype.sum_prod_type]
    let Z(x y):ιX:=lyTerm Tg W t' kR r s F' T_ Ω x y
    apply Eq.trans (_: _=∑ x:ρ,∑ y:ρ,Z x y)
    · unfold Z lyTerm
      simp_rw [sum_comm (s:=(univ:Finset SU.Slot)) (t:=(univ:Finset ρ))]
    · exact sum_congr rfl (fun x _=>sum_congr rfl (fun y _=>pict_r Tg W t' kR r s F' T_ Ω x y))
  simp_rw [kicks,sum_add_distrib,hh]
  rfl

-- Mixed orientations counted once; same tags are still ordered half.
lemma split_ph_charge :
    lump Ax (fun K=>crumb (F' T_).val K) Xm O Rt =
      (∑ r∈hue_I PO.val.2,∑ s∈hue_I PO.val.2,
        ∑ p:SU.Slot,∑ q:SU.Slot,
        ranks [(true,(r,p)),(false,(s,q))] Ω
          (orbitPH (F' T_) (r,p) (s,q)) Xm O) +
      (∑ tag:Bool,∑ r∈hue_I PO.val.2,∑ s∈hue_I PO.val.2,
        ∑ p:SU.Slot,∑ q:SU.Slot,
        ranks [(tag,(r,p)),(tag,(s,q))] Ω
          ((1/2:ℂ)*portB (F' T_).val (tag,(r,p)) (tag,(s,q))) Xm O) := by
  rw [←degreeTwo_wheat]
  rw [lump_all_ordered Xm Ω O (camp PO.val.2) (F' T_) Rt rfl,camp_prod]
  simp_rw [sum_product]
  -- Both input Bool sums are exact finite sums, not a phase assumption.
  simp_rw [Finset.sum_bool]
  let H(a b:Bool)(r s:Rock (mid P B))(p q:SU.Slot):FC CM:=
    ranks [(a,(r,p)),(b,(s,q))] Ω
      ((1/2:ℂ)*portB (F' T_).val (a,(r,p)) (b,(s,q))) Xm O
  -- Arrange the four Boolean sectors. Opposite orientation has the
  -- simultaneous sign in both port and exterior word.
  have hswap(r s:Rock (mid P B))(p q:SU.Slot):
      H false true r s p q=H true false s r q p := by
    unfold H
    rw [ranks_half_port Xm Ω O,ranks_half_port Xm Ω O,
      ranks_port_swap Xm Ω O (F' T_)]
  simp_rw [sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib]
  -- Reindex only the two complete mixed sums, never same-tag terms.
  simp [H,hswap,ranks_half_port,orbitPH,mul_comm,←Finset.smul_sum]
  abel

lemma winHEven (J:Finset (Support (Domain P B)×Support (Domain P B))):
    lump Ax (fun K=>crumb (F' T_).val K) Xm O Rt =
      (∑ r∈hue_I PO.val.2,∑ s∈hue_I PO.val.2,
        crownM (S:=S) Tg Y t' kR F' T_ Ω r s) O+
      current (S:=S) Tg W t' kR F' T_ (univ\J) PO.val.2 Ω O+
      current (S:=S) Tg W t' kR F' T_ J PO.val.2 Ω O+
      ∑ tag:Bool,(currentSame (S:=S) Tg W t' kR F' PO T_ Rt tag (univ\J) O+
        currentSame (S:=S) Tg W t' kR F' PO T_ Rt tag J O) := by
  rw [split_ph_charge]
  have hm(r s:Rock (mid P B)):=mixedOpen (S:=S) Tg W Y g_ t' kR F' T_ Rt r s
  have hc(tag:Bool)(r s:Rock (mid P B)):=chargedOpen (S:=S) Tg W Y g_ t' kR F' T_ Rt tag r s
  -- Apply exact mixed and charged owner openings first, then split J
  -- and its complement in every genuine support pair sum.
  simp_rw [←Finset.sum_apply,hm,hc]
  unfold current currentSame ancient ancientSame
  simp_rw [←sum_sdiff (subset_univ J)]
  simp only [Finset.sum_apply,Finset.sum_add_distrib]
  abel
end
end YM.CF.Oath.SameTag
