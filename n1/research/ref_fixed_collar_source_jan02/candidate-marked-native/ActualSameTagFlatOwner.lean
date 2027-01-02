import ActualSameTagFlatAggregation
import YM.CF.Hype.Ware
import YM.CF.Muse.Pure
import YM.CF.Muse.Gates
set_option autoImplicit false
set_option maxHeartbeats 390000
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
local notation "PX" b:max a:max=> (twigExt (b,a))
local notation "β"=> bring t' Tg
local notation "Xm"=> cala G S g_ t t' W Y Tg kR
-- reindex independent True Tilt.Axis. Metric after PE.Z.W. EACH (p,q) coarse independent shape.ALL order consensus
variable (F':RegBudget (mid P B))(DΦ:Finset (Scree.Hub (mid P B)))
local notation "Xρ"=> (γl x (Domain P B))
local notation "KΩ"=> (Finset (Support (Domain P B)))
local notation "SX"=> (StackL F' DΦ)
-- stack includes all.Slip combined separately. ANY charges.
local notation "ρk"=> (inbool (Domain P B) x)
variable (X: Finset (Support (Domain P B)))(U:Pane (mid N B))
local notation "Fv"=> (pulled G (bring t' Tg) W SX X)
local notation "tU"=> (bring t' Tg)
local notation "LI"=> (frame_w Fv)
variable (u:∀ i∈ DΦ,∀ (W':Pane (mid P B)), Flour (camp i.val.2) ((F' i W').val))
-- localized docks for reanchor tariff exactly first endpoint. Edge h. support.C. Without revolution. 
variable (i:Scree.Hub (mid P B))(p₁ p₂:Rock (mid P B))(q₁ q₂:Rock (mid N B))(Y Z:Support (Domain P B))
variable (tag:Bool)(u0:Ket SU.Aux)(hu0:‖u0‖=1)
local notation "Θ"=> lyricSameMat Tg W t' tag p₁ p₂ (F' i) 1 Y Z q₁ q₂
local notation "oQ"=> (S.ratio.parent i.val.1)
variable(Qx:TailB→Support (Domain P B)→Toll (Iota G))(pR:∀ i B,Suite (badge _) (pinH G t true) (pinH G t false) B (Qx i B) (W i B))
variable {u0:ℝ}(h: Prism.Rock (mid P B))
local notation "vZ"=> (hatY S)
variable (hv:S.ratio=ratio G)
open PhysicalNext.JointLoad PhysicalNext.JointLoad.Heir Siete
variable (hiZ:Cube.node p₁.1∈ i.val.2)(hj:Cube.node p₂.1∈ i.val.2)(hY:Y∈inbool (Domain P B) x)(hZ:Z∈inbool (Domain P B) x)
variable (S':BudgetPoint)(hy:Heir.Short S S' i.val.2)(hΩ:S'.B≤ 2*radiusB x)

include hiZ hj hY hZ t' pR hΩ g_ hv hy
lemma pathSame (v:Θ≠0) :
    separation oQ (posG q₁)≤cirQ x ∧ separation oQ (posG q₂)≤cirQ x ∧
    separation (posG q₁) (posG q₂)≤2*cirQ x ∧
    Haro.reelQ (posG q₁) (shiftH (posG q₁) (posG q₂))⊆
      Lattice.halo (45*(1+radiusB x)) {oQ} := by
  have h1:fyL G tag W tU Y p₁ q₁≠0:=by
    intro hz; apply v; cases tag <;> simp [lyricSameMat_true,lyricSameMat_false,hz]
  have h2:fyL G tag W tU Z p₂ q₂≠0:=by
    intro hz; apply v; cases tag <;> simp [lyricSameMat_true,lyricSameMat_false,hz]
  have hz:=(zones Tg W g_ t' i p₁ q₁ Y Qx pR hv hiZ hY S' hy hΩ tag h1).1
  have hl:=(zones Tg W g_ t' i p₂ q₂ Z Qx pR hv hj hZ S' hy hΩ tag h2).1
  refine ⟨hz,hl,(separation_triangle ..).trans (le_trans
    (add_le_add ((separation_comm _ oQ).trans_le hz) hl) (by omega)),?_⟩
  refine (visit_p _ _ oQ _ hz hl).trans (Corona.halo_mono ?_ (Subset.refl _))
  unfold cirQ; omega
variable (O:Ride S)(Zμ:Support (Domain N B))(hQ:O= Stilo.beamH Zμ)
variable (hK:Lattice.halo (45*(1+radiusB x)) {oQ} ⊆ Zμ)
variable (hZ':Zμ ⊆ Lattice.halo (ventK x kR) {oQ})
include hQ hK hZ'
lemma gableSame(v:Θ≠0):
    ∃ Q':Palot.leaf (Site (Domain N B)), Stilo.beamH Q'.val=
      primeY (S:=S) kR Y Z O ∧
      Q'.val⊆Lattice.halo (ventK x kR) {oQ}:=by
  let A:=halo kR (hatY S Y)
  let X:=halo kR (hatY S Z)
  have h1:fyL G tag W tU Y p₁ q₁≠0:=by
    intro hz; apply v; cases tag <;> simp [lyricSameMat_true,lyricSameMat_false,hz]
  have h2:fyL G tag W tU Z p₂ q₂≠0:=by
    intro hz; apply v; cases tag <;> simp [lyricSameMat_true,lyricSameMat_false,hz]
  have q:=quip Tg W g_ t' kR i p₁ q₁ Y Qx pR hv hiZ hY S' hy hΩ Zμ hK tag h1
  have hz:=quip Tg W g_ t' kR i p₂ q₂ Z Qx pR hv hj hZ S' hy hΩ Zμ hK tag h2
  have ht:oQ∈Zμ:=hK (halo_subset _ _ (mem_singleton_self _))
  let Q':=Zμ∪A∪X
  refine ⟨⟨Q',oQ,mem_union_left _ (mem_union_left _ ht)⟩,?_,
    Finset.union_subset (Finset.union_subset hZ'
      (quench Tg W g_ t' kR i p₁ q₁ Y Qx pR hv hiZ hY S' hy hΩ tag h1))
      (quench Tg W g_ t' kR i p₂ q₂ Z Qx pR hv hj hZ S' hy hΩ tag h2)⟩
  unfold primeY mark_l
  rw [hQ,mastH _ _ q,mastH (Zμ∪A) X]
  exact hz.imp id fun h v=>h (Disjoint.mono_left subset_union_left v)

omit hiZ hj hY hZ
variable (R₁:Ride S)
lemma cropSame (v:wavySame (S:=S) Tg W t' kR (F' i) i.val.2 O R₁ tag
    (γl x (Domain P B)) q₁ q₂≠0):Zone_A x S kR oQ O R₁ q₁ q₂:=by
  unfold wavySame at v
  obtain ⟨p,g,v₁⟩:=exists_ne_zero_of_sum_ne_zero v
  obtain ⟨q,k,z⟩:=exists_ne_zero_of_sum_ne_zero v₁
  unfold turnSame at z
  obtain ⟨w,f,d'⟩:=exists_ne_zero_of_sum_ne_zero z
  obtain ⟨j,r⟩:=mem_product.mp f
  have hh:primeY (S:=S) kR w.1 w.2 O=R₁:=of_not_not (fun t=>d' (if_neg t))
  have hz:Cube.node p.1∈i.val.2:=(mem_filter.mp g).2
  have hp:Cube.node q.1∈i.val.2:=(mem_filter.mp k).2
  have he:lyricSameMat Tg W t' tag p q (F' i) 1 w.1 w.2 q₁ q₂≠0:=
    fun h=>d' ((if_pos hh).trans h)
  obtain ⟨x0,y0,hv',uu⟩:=pathSame Tg W g_ t' F' i p q q₁ q₂ w.1 w.2 tag
    Qx pR hv hz hp j r S' hy hΩ he
  refine ⟨hh ▸ ((le_sup_left).trans le_sup_left),?_,x0,y0,hv',uu⟩
  rw [←hh]
  exact gableSame Tg W g_ t' kR F' i p q q₁ q₂ w.1 w.2 tag
    Qx pR hv hz hp j r S' hy hΩ O Zμ hQ hK hZ' he
end YM.CF.Oath.SameTag
