import ActualSameTagMagi
import YM.CF.Vp929.Pre.Lunar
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
local notation "F₁"=> Folk S' z' (Words S')
local notation "V_"=> Troupe S' z' (Words S')
local notation "Xo" => Hos S' z'

open Lich Iva
variable {F:Corr (Scree.mid n B)}
variable {Pν: ↥(Sil (w.step V) (coming D.Z 105 5*radiusB x))}{N0:ℕ}
local notation "Δ"=> (o.muster.post+90)*radiusB x
local notation "Ξ"=> (o.muster.loft+o.muster.post+200)*radiusB x
local notation "D'"=> Dwell ι
local notation "Xp"=> (stake (n:=LeanV (Tulip.Single (Scree.mid m B))) h)
local notation "FX"=> F₁→Raid (Dwell (Scree.mid m B))
open Engine Engine.Basin Engine.Docket Dialect
local notation "T_"=> Troupe S' z' (Words S')
local notation "Lo"=> Palot.leaf (Site (Domain m B))
local notation "De"=> T_→ Lo→ Raid D'
local notation "PZ"=> T_→Lo→ Orbit ι→ Cipher ι
local notation "oWell"=> o.muster
local notation "Loχ"=> Palot.leaf (Site (Domain m B))
local notation "Px"=> V_→Loχ→ Orbit ι→ Cipher ι
local notation "Kx"=> V_→ Loχ→ Raid (Scree.Dwell ι)
open Vow Bake Salt Stax Sour Larch
local notation "Θ'" t:max=> (cook S' (Finset.toLeft t)).flags
local notation "δ_"=> (cipherK J.n)
local notation "U_"=> (fullD (n:=ι))
variable {t bL σ κ Bv:ℝ}{nₐ:ℕ}{pW:WindV K.j 2}
variable {Z:Cellar N0 o p p' c f ag Cg} {M:Climate D.pilot R c x t bL σ κ ag Cg Bv nₐ}
namespace Focus
variable (Uq:Focus Z M pW ff)(Ty:Ids (Scree.mid m B))
local notation "Upp"=> ((tolQ p).supportExponent)
variable (Q:β∈ Year R x)(hF:Charged p' w.input K.j R.L.val h f F)
local notation "Ys'"=> Ys β F
local notation "Υ'"=> Xs β
local notation "F_"=> (Z.toLid.crew β Q).1
local notation "A0"=> (Z.toLid.choice Q (gross_shape hF (le_refl f)))
variable {Lz:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Orbit (Scree.mid m B)→Cipher (Scree.mid m B)}{Cp:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Raid (Scree.Dwell (Scree.mid m B))}
namespace LunarSame
open YM.CF.Py.SameTag YM.CF.Oath.SameTag
open YM.CF.Py.Rate.Pitching.Focus.Lunar
-- at fixed arbitrary Qw (granted equal to 1). compress correction to its footprint at 1. real-linear everywhere, valid identity on all real SMALL.
open Prism
variable (Vq:Rill.Arch w.G d)
open PhysicalNext.JointLoad.Heir
local notation "A₂"=> Scree.Hub (Scree.mid n B)→ Cipher (Scree.mid n B)
local notation "A₁"=> RegBudget (Scree.mid m B)
local notation "LΛ"=> Youth m n B→ InkD (Scree.mid m B)
local notation "RΛ"=> Roc (Scree.mid n B)
local notation "Ξm"=> Youth m n B

variable (tag:Bool)(u0:Ket SU.Aux)(hu0:‖u0‖=1)
abbrev seedSame(o:Pitching w D x)(Vq:Rill.Arch w.G d)(A:A₂)(i:Youth m n B):=
  glaspSame (H:=o.tinted 0) (X:=Xs 0) (Y:=Ys 0 (ticket A))
    V o.SheepR D.D Vq C' D.X D.jp tag i
local notation "ξS"=>seedSame (p:=p) (p':=p') o Vq tag

lemma birthSame(i:Ξm):
    glaspSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
      V o.SheepR D.D Vq C' D.X D.jp tag i= ξS (pennies F.1) i:=by
  unfold seedSame glaspSame beamSame
  change (if Short S' p' i.1.1.val.2 then _ else _) =
    (if Short S' p' i.1.1.val.2 then _ else _)
  split
  · unfold wavySame turnSame
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro a _
    unfold heatSame
    split
    · unfold lyricSameMat lyricSame pairEntry actionZ
      split <;> rfl
    · rfl
  · rfl

private lemma mileSub (H Q F:InkD η)(p:F 1=H 1-Q 1)(a b:Rock η):
    mileT a b tag tag (F 1)=mileT a b tag tag (H 1)-mileT a b tag tag (Q 1):=by
  unfold mileT
  ext i j
  simp only [p,Matrix.sub_apply,Matrix.of_apply,Prism.port_eq]
  split
  · exact (sub_self _).symm
  refine Eq.trans ?_ (mul_sub ..)
  exact congrArg _ (Mew.chipV _|>.map_sub ..)

private lemma mileScale (H F:InkD η)(z:ℂ)(p:F 1=z•H 1)(a b:Rock η):
    mileT a b tag tag (F 1)=z•mileT a b tag tag (H 1):=by
  unfold mileT
  ext i j
  simp only [p,Matrix.smul_apply,Matrix.of_apply,Prism.port_eq]
  split
  · exact (smul_zero _).symm
  rw [smul_eq_mul,←mul_left_comm]
  rfl

lemma seedSub(F G:A₂)(i:Ξm):ξS (F-G) i=ξS F i-ξS G i:=by
  unfold seedSame glaspSame beamSame
  split; swap; exact (sub_self _).symm
  unfold wavySame turnSame
  simp_rw [←sum_sub_distrib]
  refine sum_congr rfl fun j _=>sum_congr rfl fun k _=>sum_congr rfl fun a _=>?_
  unfold heatSame
  split; swap; exact (sub_self _).symm
  cases tag <;> simp only [lyricSameMat_true,lyricSameMat_false]
  <;> rw [mileSub _ _ _ _ (p:=?_),mul_sub,sub_mul]
  <;> unfold actionZ <;> split <;> first | rfl | exact (sub_self _).symm

lemma seedScale(F:A₂)(z:ℂ)(i:Ξm):ξS (z•F) i=z•ξS F i:=by
  unfold seedSame glaspSame beamSame
  split; swap; exact (smul_zero _).symm
  unfold wavySame turnSame
  simp_rw [smul_sum]
  refine sum_congr rfl fun j _=>sum_congr rfl fun k _=>sum_congr rfl fun a _=>?_
  unfold heatSame
  split; swap; exact (smul_zero _).symm
  cases tag <;> simp only [lyricSameMat_true,lyricSameMat_false]
  <;> rw [mileScale _ _ _ _ (p:=?_),mul_smul_comm,Matrix.smul_mul]
  <;> unfold actionZ <;> split <;> first | rfl | exact (smul_zero _).symm

abbrev sunSame(o:Pitching w D x)(A:A₂):Youth m n B→InkD (Scree.mid m B):=
  fun i U=>⟨carsSame u0 tag i.2.2.1 i.2.2.2 U
      (seedSame (p:=p) (p':=p') o Vq tag A i),by
    change Flour univ (carsSame _ _ _ _ _ _)
    unfold carsSame lineSame
    exact Flour.sum _ (fun a _=>Flour.sum _ fun b _=>
      (Flour.putPut _ (mem_univ _) (mem_univ _)).smul _)⟩
local notation "S0"=>sunSame (p:=p) (p':=p') Vq tag u0
lemma sunSame_sub(F G:A₂):S0 o (F-G)=S0 o F-S0 o G:=by
  funext i U
  apply Subtype.ext
  change carsSame _ _ _ _ _ _=carsSame _ _ _ _ _ _-carsSame _ _ _ _ _ _
  rw [seedSub]
  unfold carsSame taxiSame turnTrue turnFalse unturnTrue unturnFalse Haro.taxi lineSame
  cases tag <;> simp [sub_mul,mul_sub,Matrix.sub_apply,sub_smul,sum_sub_distrib]

lemma sunSame_scale(F:A₂)(z:ℂ):S0 o (z•F)=z•S0 o F:=by
  funext i U
  apply Subtype.ext
  change carsSame _ _ _ _ _ _=z•carsSame _ _ _ _ _ _
  rw [seedScale]
  unfold carsSame taxiSame turnTrue turnFalse unturnTrue unturnFalse Haro.taxi lineSame
  cases tag <;> simp [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,mul_smul,smul_sum]
end LunarSame
end Focus
end Pitching
end YM.CF.Py.Rate
