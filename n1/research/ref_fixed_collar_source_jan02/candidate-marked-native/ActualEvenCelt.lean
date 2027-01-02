import ActualEvenLoam
import ActualEvenLull
import ActualEvenSaltStorm
import ActualEvenBase
import ActualEvenGroup
import ActualEvenWinH
import ActualEvenMixedCoil
import ActualEvenMixedCoat
import ActualEvenMixedOwe
import ActualSameTagCoilH
import ActualSameTagCoatV
import ActualSameTagOwe
import YM.CF.Oath.Pause
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Oath.SameTag
open YM.CF.Oath YM.CF.Prism.SameTagRisk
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
local notation "B_"=> (More N)
local notation "S₁"=> (Domain N B)
local notation "dN"=> Directions SU.group (More N)
local notation "tL"=> mid P B
local notation "sL"=> mid N B
variable {r d':ℕ}
open PhysicalNext.JointLoad PhysicalNext.JointLoad.Heir Siete
variable (F:Pilot)
-- S0 pre-L security.
variable {s u:ℝ}{q q':Chi}
local notation "tfx"=> (radiusB x)
open Feu Feu.Corset Haro
variable (D:Corset d q' u (k+2) k')(pV:BudgetPoint)
variable {σ:ℝ}(Z:Pluck R)(U:Grasp V.U B d)(W:GivenX V U){Xs: GramM (mid N B)}{Y: GramM (mid P B)}{M:Sheep V U W G Y.J Xs.J (k+2) n A}(P_:∀ X: Support (Domain P B),Lend P B d X)(H:Muster G S x d T)
variable {γ α:ℝ} (uF:Fend V H M Z F q Y.p Xs.p γ α j l r)
local notation "LQ"=> ((H.post+90)*radiusB x)
-- CURRENT rods. step purchased.F.Shape representative static
local notation "H_X"=> F.hat R x
local notation "V'"=> (stilK tfx)^k'
local notation "Y'"=> Y.p
variable {q'' q0 : ℝ}(w':Hive.Vista U Y.J.M Y.J.P P_ (k+2) M.q ((Fintype.card Play:ℝ)*q'') M.lot M.tone)
open Jet Plume Eire.Dress

variable (Fκ:FerryP H F K R D) (φ: Xs.p.power=k')
variable{G₀:Scree.Loom (mid N B)}{G₁:Scree.Loom (mid P B)}(D_: Girt.EvenSource.BaseEven U G Y G₀ G₁ q' u)(L0: StageP V H Y Xs U)
local notation "Φ"=> F.hat R x
local notation "tV"=> (temp x)
variable (Cp: Plume.Cord S)(K_:Fairy S (F.hat R x) Cp)(Tp:Ids (mid N B))(U':Pane (mid N B))(i:Roc (mid P B))(O:Ride S)(y:pingS (temp x) (Stilo.bay O) U')
local notation "N_"=> mid N B
local notation "vT"=> (Vmove x U')
local notation "W'"=> (Stilo.bay O)
local notation "sX"=> Stake.EvenSource.ArchEven D_ uF.head.scaleP H
local notation "I_"=> lineP Xs.p (S.ratio.parent i.1.val.1) (Stilo.bay O) (radiusB x)
local notation "pp"=> subtK (r:=r) S i
local notation "G'"=> (fun U:Pane (mid N B)=> Stake.EvenSource.GritEven D_ uF P_ w' (U,Tp) Cp)
local notation "Yx"=> (fun U' : Pane (mid N B)=> (G' U').heatT pp)
local notation "Ω"=> (fun i:Directions SU.group (Domain N B)=> (G' (vT (I_ i))).coats pp) -- notation `i` captures!? hygiene danger. test
local notation "MK" U:max=> (Plume.cort (S:=S) U Cp)
local notation "T_'"=> Cp.2.2
local notation "S2"=> (Eire.trot S (Plume.cort U' Cp) (kop S r))
variable (χ:x=x)
local notation "SB"=> (BranchX (r:=r) S (vast (k:=Z.N1*radiusB x) H) LQ)
variable {a a' s0:ℝ}(hx:a < s)(hu:0<a')(hu':a' < u)
variable (Qp: Palot.fits (BranchX (r:=r) S (vast (k:=Z.N1*radiusB x) H) ((H.post+90)*radiusB x)) (subtK (r:=r) S i) O)
variable (k₀ k₁:ℕ)(A_: Roof (mid N B) s s0 k₀ G₀)(A₁: Roof (mid P B) s s0 k₁ G₁)(heV:k₀+k₁ ≤ radiusB x)(η':l≤18)(ss:s ≤ s0)(tK:s0 < d)(hU:u< firstRadius SU.group) (hpZ:fiery SU.group x R.L < s)
variable (hv:∀ (Q: Monk SU.group S), Chir Q x → ‖Q.z‖≤ F.hat R x → Bell S Q x T H.trot H.room H.post H.beta a a')
local notation "ΛX"=> (erosion ((H.post+70)*radiusB x) (Stilo.bay O))
local notation "Jc"=> school (MK U') r H
local notation "Ξ"=> (subtK (r:=r) S i)
local notation "KT"=> (kop S r)
variable (M₀ a0 C C' v w t:ℝ)(R0:PlanS k Xs.p Y.p i O (cort U' Cp) (school (cort U' Cp) r H) T R M₀ a0 C C' v w r l x)
local notation "o"=> S.ratio.parent i.1.val.1
local notation "x0"=> (i.1.val.2)
local notation "pe"=> (Y.p)
local notation "𝔛"=> (Xs.p)
local notation "Hv"=> (Jc ∘ (vT∘ I_))
local notation "n₀"=> Directions SU.group (Domain N B)
-- use simple local E spectral energy with tags.V Caps. Coarse near V only. No derivative of Key prints.S exact on patch.H true regardless Sort. 
-- curvature & closeness. rail payment μ angles—η post only. LamQ buy. use V.tender.
section
local notation "Tρ"=> (Support (Domain P B))
local notation "cΩ"=> (Scree.mid N B)
local notation "uΦ"=> (actionZ Y i ∘ Jc)
variable {vK Kρ K₁ ε Bz:ℝ}
variable (oθ:Find Xs.p Y.p k n x R.L)(Jp:PactH d u ε Bz q' (k+2) k' D)
variable (F':Raid (Dwell (mid P B)))(Q CC:ℝ)(Xf:Scree.EvenSource.EvenPressB Y.p i.1 (actionZ Y i) Q CC)(hQ:0≤Q)(fF:∀ U,BedP Y.p U (actionZ Y i) i.1 F')(fP:∀ i,0≤ F' i)
local notation "Λ"=> Heir.reach x
local notation "£V"=> vT ∘ I_
variable (W_X: Rill.Arch G d)(tW:W_X.val=1)
variable (g':Seat (mid N B)→ SU.E)(p:Canvas Xs.p (S.ratio.parent i.1.val.1) (Heir.reach x) U' g' k Kρ)
variable (r₂ r₃:Prism.Rock (mid P B))(p₂ p₃:Prism.Rock (mid N B))(zU:r₂∈ hue_I i.1.val.2)(zV:r₃∈ hue_I i.1.val.2)(hlim:Kρ*Xs.p.threshold*(1+(Heir.reach x:ℝ))<u)
variable (X' Y₀:Support (Domain P B))
local notation "tX"=> bring Jp.ink
local notation "£o"=> (g' ∘ (ratio G).parent)
local notation "Rp"=> ((M.X))
variable(Qx:TailB→Support (Domain P B)→Toll (Iota G))(X00:∀ i x, Suite (badge _) (pinH G d true) (pinH G d false) x (Qx i x) (M.X i x))
variable (hf:insideS X' x)(uX:mark_l S ((H.post+90)*radiusB x) X'≤ O)(sh: Short S Y.p i.1.val.2)(hK:0≤ Kρ)
local notation "LY" a:max b:max => (fun u: Pane (mid P B)=>fun F:Rill.Arch G d=>lyric G Jp.ink (M.X) (actionZ Y i) a b r₂ r₃ p₂ p₃ u F)
variable (hv₀:insideS Y₀ x)(z0:mark_l S ((H.post+90)*radiusB x) Y₀ ≤ O)
variable (hY:Risk k (fun z:Directions SU.group (Domain N B)=> CharM (actionZ Y i) r₂ r₃ (gauge (g' ∘ (ratio G).parent) (Feu.Corset.school (Plume.cort U' Cp) r H (Vmove x U' (lineP Xs.p (S.ratio.parent i.1.val.1) (Stilo.bay O) (radiusB x) z))))) (CharM (actionZ Y i) r₂ r₃ 1) 0 ε (Haro.horn*Prism.crack F' r₂ r₃))
variable (Vv:TubeP k k' Kρ ε t x)(Yb:ε≤1)
local notation "Zp"=> (Qx (true,true) X')
local notation "Xp"=> (Qx (true,false) Y₀)
local notation "U₁"=> paintL G r₂ p₂ Zp
local notation "U₂"=> paintL G r₃ p₃ Xp
local notation "Yo"=> LY X' Y₀
local notation "kρ"=> Prism.crack F' r₂ r₃
local notation "sa"=> ((k+1:ℝ)*(1+wheel_l k)* θ_I k Haro.horn (Haro.horn*kρ) Haro.horn*ε)
-- combine ANY PH mesh: for output.Be REL sizes. preserve art energies before.W using halo Ω. Masks killed to ForceP while preserving logs later. Stamp local.Path shift exact. χ. W_X fixed.
local notation "ζp"=> (paintL G r₂ p₂ Zp)
local notation "Ω₀" => (hostX (l:=LQ) S i).val
local notation "Ψ_"=> Stilo.beamH Ω₀
local notation "TC"=> LeanV (Single (mid N B))
local notation "ιη"=> Track (Ride S) (FC TC)
local notation "𝓙"=> Tρ × Tρ
local notation "J₀"=> γl x (Domain P B)
variable (J:Finset ((Support (Domain P B))×Support (Domain P B))) (h':J⊆ γl x (Domain P B))
local notation "Φr"=> (actionZ Y i)
local notation "Σ_X"=> (ancient (G:=G) (S:=S) J Φr M.X Jp.ink r₂ r₃ LQ Ψ_)
local notation "Σ'X"=> (bornY (G:=G) (S:=S) J Φr M.X Jp.ink r₂ r₃ LQ Ψ_)
local notation "Z_A" z:max t:max s:max j:max=> (paintL G r₂ t (Qx (true,true) s)*(paintL G r₃ j (Qx (true,false) z))) -- unused
-- ACT Φ axis. root.ALL W.Edges projected.
variable (Xc:SkyC k C) (hM:1 ≤ M₀)(ha:1≤ a0)
local notation "Lφ"=> meritT C Xc Y.p (i.1.val.2) H.post M₀ a0
local notation "Fχ"=> (Lφ• F' :Raid (Dwell (mid P B)))
local notation "Φρ"=> ((actionZ Y i) ∘ Hv)
local notation "Σκ"=> (mapK (S:=S) LQ Qx r₂ r₃ Ω₀ (lip (k+2)^2*Prism.crack Fχ r₂ r₃) J)
variable (Xp₀:SuitP k C')(vh':v=(R.L.val:ℝ)⁻¹^2)(Wol:0≤w)(heV': ε ≤ 1)(hρ:Xp₀.C*(R.L.val:ℝ)⁻¹^2 ≤ ε)(hlimP:w*Xs.p.threshold*(1+(Heir.reach x:ℝ))<u)(vP:TubeP k k' w ε 1 x)
local notation "Jq"=> γl x (Domain P B)
local notation "TCp"=> (Finset (Dwell (mid N B)))
local notation "T1"=> (Track (Ride S) (Raid TC))
variable (Qv: Grave→Support (Domain P B)→Toll (Iota G))(Y00:∀ i x, Suite (badge _) (pinH G d true) (pinH G d true) x (Qv i x) (heal G d M.Y i x))
local notation "KN"=> (doleK (S:=S) (G:=G))
local notation "PK"=> (Φr)
local notation "Ξq"=> (Jade.EvenSource.loamEven V F Z M P_ w' uF D_ (subtK (r:=r) S i))
local notation "LF" y:max=> ((Ξq O ((£V y),Tp) Cp).val)
local notation "LΦ"=> Wheat (camp x0)
local notation "LX"=> (fun y:n₀=>Feu.Corset.lump (perm_p LΦ) (fun i'=>crumb (Φρ y).val i') (Yx (£V y)) O Ω₀)
-- output residual = raw Φ - reopened part. Exactly lift for reg only includes PH principal openings.
-- purchase all controls at Ω, lifts PH money minted above. 
local notation "μs"=> money_s (Y:=Y) H i M₀ a0 C F' Xc Qv
local notation "μl"=> money (Y:=Y) H i M₀ a0 C F' Qx Xc
local notation "μp"=> moneyZ (k:=k) H i F' Qx ε
local notation "GT"=> gateQ (M:=M) V D U W H i Jp W_X
local notation "PU"=> puls (Y:=Y) H i M₀ a0 C F' Qx Xc Qv ε
local notation "TH"=> (fun y:n₀=> LX y- GT (£V y) O)
variable (u0:Ket SU.Aux)(hu0:‖u0‖=1)
def sameBornSum (tag:Bool)(V:Pane (mid N B)):ιη :=
  ∑ r∈hue_I x0,∑ s∈hue_I x0,
    ∑ a∈Jq,bornSame (S:=S) W_X M.X Jp.ink LQ tag r s Φr
      Ψ_ a.1 a.2 u0 V

def chargedMoney (tag:Bool)(r s:Rock (mid P B)):T1 :=
  mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (lip (k+2)^2*rawCrack tag Fχ r s) (univ\Jq) +
  mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (levySame k (rawCrack tag F' r s) ε) Jq

local notation "chargedGate" v:max=> (∑ tag:Bool,
  ∑ r∈hue_I x0,∑ s∈hue_I x0,
    ∑ a∈Jq,bornSame (S:=S) W_X M.X Jp.ink LQ tag r s Φr Ψ_ a.1 a.2 u0 v)

local notation "chargedLedger" => (∑ tag:Bool,∑ r∈hue_I x0,∑ s∈hue_I x0,
  mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (lip (k+2)^2*rawCrack tag Fχ r s) (univ\Jq) +
  mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (levySame k (rawCrack tag F' r s) ε) Jq)

include uF oθ Jp φ D_ Fκ w' hU hx hu hu' heV A_ A₁ hv η' hpZ y Qp sh K_ R0 L0 Xf hQ fF hM ha X00
include tW vP hlimP hρ heV' Wol vh' Xp₀ Y00 fP hu0
lemma celtEven : Woody k (fun y:n₀=>LX y-GT (£V y) O-chargedGate (£V y) O)
    0 (PU O+chargedLedger O) := by
  -- The selected physical Y/Girt.EvenSource.BaseEven/StageP and all physical operators
  -- remain unchanged. The Canvas is a proof witness only.
  obtain ⟨gZ,hG,vG⟩:=coilH_even V F D Z U W H uF Fκ φ L0 Cp K_ U' i O
    y Qp M₀ a0 C C' v w R0 oθ F' Q CC Xf hQ fF fP Xp₀ vh' sh
  obtain ⟨gS,hGS,vGS⟩:=coilH_same V F D Z U W H uF Fκ φ L0 Cp K_ U' i O
    y Qp M₀ a0 C C' v w R0 oθ F' Q CC Xf hQ fF fP Xp₀ vh' u0 hu0 sh
  let S':=hue_I x0
  let Fx(r s:Rock (mid P B))(xx:n₀):=
    crownM (S:=S) (Ω xx) M.Y Jp.ink LQ Φr (Hv xx) Ψ_ r s O
  let L(r s:Rock (mid P B))(xx:n₀):=
    ancient (S:=S) (univ\Jq) Φr M.X Jp.ink r s LQ Ψ_ (Ω xx) (Hv xx) O
  let P'(r s:Rock (mid P B))(xx:n₀):=
    ancient (S:=S) Jq Φr M.X Jp.ink r s LQ Ψ_ (Ω xx) (Hv xx) O -
    bornY (S:=S) Jq Φr M.X Jp.ink r s LQ Ψ_ W_X (£V xx) O
  have hy(p q:Single (mid P B)):=per_l_even V F D Z U W P_ H uF w' Fκ φ D_ L0
    Cp K_ Tp U' i O y hx hu hu' Qp k₀ k₁ A_ A₁ heV η' hU hpZ hv
    M₀ a0 C C' v w R0 oθ Jp F' Q CC Xf fF Qx X00 sh Xc hM ha Qv Y00 p q
  have hm(r s:Rock (mid P B))(hr:r∈S')(hs:s∈S'):
      Woody k (Fx r s+L r s+P' r s) 0 ((μs r s+μl r s+μp r s) O) := by
    have hmix:=vG r s (mem_filter.mp hr).2 (mem_filter.mp hs).2
    have hsc:Woody k (Fx r s) 0 (μs r s O):=by
      let W(i j:SU.Slot):=KN (r,i) (s,j) LQ Qv Ω₀ (k+2) (Worm (r,i) (s,j) Fχ)
      let U(i j:SU.Slot)(xx:n₀):=frostM (S:=S) (r,i) (s,j) (Ω xx) M.Y
        Jp.ink LQ Ψ_ (orbitPH (Φρ xx) (r,i) (s,j)) O
      have he(j:SU.Slot):=sum_W univ (W j) O (U j) 0 (fun i _=>hy (r,j) (s,i))
      let Z(i:SU.Slot)(v:n₀):=∑ j:SU.Slot,U i j v
      refine (sum_W univ (fun i:SU.Slot=>∑ j:SU.Slot,W i j) O Z 0
        (fun i _=>he i)).germ ?_
      filter_upwards with v
      unfold Fx crownM
      simp [Finset.sum_apply]
    have hl:=coatV_even V F D Z U W P_ H uF w' Fκ φ D_ L0 Cp K_ Tp U' i O
      y hx hu hu' Qp k₀ k₁ A_ A₁ heV η' hU hpZ hv M₀ a0 C C' v w R0
      oθ Jp F' Q CC Xf fF r s Qx X00 sh (univ\Jq) Xc hM ha
    have hp:=MixedEven.oweZ_even V F D Z U W P_ H uF w' Fκ φ D_ Cp K_ Tp U' i O
      y hx hu hu' Qp k₀ k₁ A_ A₁ heV η' hU hpZ hv 1 oθ Jp F' Q CC Xf hQ
      W_X tW gZ hG r s hr hs hlimP Qx X00 sh Wol (risk_m _ _ hmix hρ) vP heV' Jq (Subset.refl _)
    exact (hsc.addP hl).addP hp
  let MF(r s:Rock (mid P B))(v:n₀):=Fx r s v+L r s v+P' r s v
  let MW(r s:Rock (mid P B)):=μs r s+μl r s+μp r s
  have hm1(r:Rock (mid P B))(hr:r∈S'):=sum_W S' (MW r) O (MF r) 0 (fun s hs=>hm r s hr hs)
  have hM:=sum_W S' (fun r=>∑ s∈S',MW r s) O
    (fun r x=>∑ s∈S',MF r s x) 0 hm1
  let CF (tag:Bool)(r s:Rock (mid P B))(y:n₀):=
    ancientSame (S:=S) (Ω y) M.X Jp.ink LQ tag r s Φr (Hv y) Ψ_ (univ\Jq) O+
    (ancientSame (S:=S) (Ω y) M.X Jp.ink LQ tag r s Φr (Hv y) Ψ_ Jq O-
      (∑ a∈Jq,bornSame (S:=S) W_X M.X Jp.ink LQ tag r s Φr Ψ_ a.1 a.2 u0 (£V y)) O)
  let CW(tag:Bool)(r s:Rock (mid P B)):=mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (lip (k+2)^2*rawCrack tag Fχ r s) (univ\Jq)+
    mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ (levySame k (rawCrack tag F' r s) ε) Jq
  have hc(tag:Bool)(r s:Rock (mid P B))(hr:r∈S')(hs:s∈S'):
      Woody k (CF tag r s) 0 (CW tag r s O) := by
    have hraw:=vGS r s (mem_filter.mp hr).2 (mem_filter.mp hs).2 tag
    have hl:=coatV_same V F D Z U W P_ H uF w' Fκ φ D_ L0 Cp K_ Tp U' i O
      y hx hu hu' Qp k₀ k₁ A_ A₁ heV η' hU hpZ hv M₀ a0 C C' v w R0
      oθ Jp F' Q CC Xf fF r s Qx X00 sh (univ\Jq) Xc hM ha tag
    have hp:=oweSame V F D Z U W P_ H uF w' Fκ φ D_ Cp K_ Tp U' i O
      y hx hu hu' Qp k₀ k₁ A_ A₁ heV η' hU hpZ hv 1 oθ Jp F' Q CC Xf
      W_X tW gS hGS r s hr hs hlimP Qx X00 sh Wol tag u0 hu0
      (risk_m _ _ hraw hρ) vP heV' Jq (Subset.refl _)
    exact hl.addP hp
  have hc1(tag:Bool)(r:Rock (mid P B))(hr:r∈S'):=
    sum_W S' (CW tag r) O (CF tag r) 0 (fun s hs=>hc tag r s hr hs)
  have hc2(tag:Bool):=sum_W S' (fun r=>∑ s∈S',CW tag r s) O
    (fun r x=>∑ s∈S',CF tag r s x) 0 (hc1 tag)
  have hC:=sum_W univ (fun tag=>∑ r∈S',∑ s∈S',CW tag r s) O
    (fun tag x=>∑ r∈S',∑ s∈S',CF tag r s x) 0 (fun tag _=>hc2 tag)
  refine (hM.addP hC).germ ?_
  filter_upwards with x
  -- Exact complete physical degree-two decomposition before pricing.
  have he:=winHEven (S:=S) (Ω x) M.X M.Y M.oddP Jp.ink LQ Φr i.1
    (Hv x) Ω₀ O Jq
  change _=LX x-GT (£V x) O-chargedGate (£V x) O
  rw [show LX x=_ from he]
  unfold MF Fx L P' CF currentSame gateQ current
  simp only [Finset.sum_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel
end
end YM.CF.Oath.SameTag
