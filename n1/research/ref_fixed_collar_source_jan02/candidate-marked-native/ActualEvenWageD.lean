import ActualEvenLoam
import ActualEvenLull
import ActualEvenSaltStorm
import ActualEvenBase
import ActualEvenGroup
import ActualSameTagCurrency
import ActualEvenInputPrice
import YM.CF.Oath.Bag
import YM.CF.Oath.Root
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
variable (F':Raid (Dwell (mid P B)))(Q CC:ℝ)(Xf:PressB Y.p i.1 (actionZ Y i) Q CC)(fF:∀ U,BedP Y.p U (actionZ Y i) i.1 F')(fP:∀ i,0≤ F' i)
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
-- dynamic.Lead PAY large mask E visible.Act unstable. stamps. Goal Strung ≤share `..Ffld`. proof.
variable {Uq uT hκ oΦ : ℝ}(X00': RoofT V (M_:=M) Qx Qv)
local notation "Qz"=> l+90
local notation "a₀"=> M.r0
local notation "sH"=> (a₀/2)
local notation "HX"=> (population*(A*followV [] G.count))
local notation "HY"=> (population*M.r1) -- size.R.From V. tune Xt
variable (hpre_b:Uq*2*Yaw.χ (l+90) ≤ radiusB x*(M.r0/2))(po:0≤Uq)(pe':0≤ε)(vt:0≤ hκ)(hx':0<Q)(T_:∑ i':Finset (Dwell (mid P B)), Scree.tariff Y.p i.1.val.1 Q i'*F' i'≤CC)
local notation "B'_V"=> (Stilo.bay O)
open Trees
local notation "tq"=> Scree.tariff Xs.p o hκ
local notation "cZ"=> currency (radiusB x) Uq Ω₀
local notation "zPh"=> pulseZ -- unused
local notation "Zx"=> (lorp Uq Qz Xs.p.power HX)
include X00' uF vt hpre_b po hM ha oθ fP pe'

local notation "CΩ"=> CW Xc.cash
local notation "Δp"=> (Real.exp (-sH*(radiusB x:ℝ)))
local notation "Pt"=> Haro.amt Xs.p.power i.1.val.1 r₂ r₃
local notation "Dp"=> Prism.crack Fχ r₂ r₃
local notation "Tp'"=> (Pt*hκ^2)
local notation "PF"=> (Real.exp (Uq*Yaw.χ Qz))
local notation "QA"=> (lip (k+2)^2)
local notation "VY"=> (levyC k kρ ε)
local notation "tA"=> (PF *(lip (k+2)*HY)*(cZ*Dp))
local notation "tB"=> (cZ*Δp*Zx*(Tp'*(QA* Dp)))
local notation "tC"=> (cZ*Zx*(Tp'*VY))
variable (q₃ ε':ℝ)(hr₀:Push.AbsoluteSums.Footprint.reserve Y.p.supportExponent Uq (Push.AbsoluteSums.Footprint.conversion S.ratio (H.post+90+5)) ε')
include X00' uF vt hpre_b po hM ha oθ fP pe'
local notation "Λκ" => Dp
local notation "HC"=> (hκ^2)
local notation "QC"=> Q^2
local notation "γr"=> crack Fχ
local notation "rte"=> (PF*(lip (k+2)*HY))
local notation "Φt"=> (rte + Δp * Zx*(hκ^2*QA) + Zx * (hκ^2 * levyC k 1 ε))
local notation "Φy"=> (Φt/Q^2)
include hr₀ T_ hx'
local notation "chargedLedger" => (∑ tag:Bool,∑ r∈hue_I x0,∑ s∈hue_I x0,
  mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (lip (k+2)^2*rawCrack tag Fχ r s) (univ\Jq)+
  mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
    (levySame k (rawCrack tag F' r s) ε) Jq)

lemma wageDEven : 0≤PU+chargedLedger ∧
    Strung Ω₀ (rateT tq (PU+chargedLedger)) (radiusB x) Uq
      ((Φt/Q^2)*(cZ*(Lφ*CC))) := by
  let S':=hue_I x0
  let WR(r s:Rock (mid P B)):=μs r s+μl r s+μp r s
  let WC(tag:Bool)(r s:Rock (mid P B)):=
    mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
      (lip (k+2)^2*rawCrack tag Fχ r s) (univ\Jq)+
    mapSame (G:=G) (S:=S) tag Qx r s Ψ_ LQ
      (levySame k (rawCrack tag F' r s) ε) Jq
  have he:=oθ.hK.trans oθ.hL.symm
  let A₀(r s:Rock (mid P B)):=Haro.amt Y.p.power i.1.val.1 r s
  let HM(r s:Rock (mid P B)):=A₀ r s*Q^2*γr r s
  let Hcharged(tag:Bool)(r s:Rock (mid P B)):=A₀ r s*Q^2*rawCrack tag Fχ r s
  let g:=Φy*cZ
  have hA(r s:Rock (mid P B)):1≤A₀ r s:=one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hT:1≤Lφ:=(sharp_m (l:=l) H i M₀ a0 C oθ Xc hM ha).1
  have ht:0≤Fχ:=smul_nonneg (zero_le_one.trans hT) fP
  have hM0(r s:Rock (mid P B)):0≤HM r s:=mul_nonneg (mul_nonneg
    (zero_le_one.trans (hA r s)) (by positivity)) (sum_nonneg fun i _=>sum_nonneg fun j _=>ht _)
  have hC0(tag:Bool)(r s:Rock (mid P B)):0≤Hcharged tag r s:=mul_nonneg
    (mul_nonneg (zero_le_one.trans (hA r s)) (by positivity))
    (sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> simp [ht])
  have hx:0≤Zx:=by unfold lorp; rw [mul_assoc _ (flavor*_) _,←sq]; unfold flavor; positivity
  have hv:0≤rte:=by apply mul_nonneg (Real.exp_pos _).le (mul_nonneg (richP _) _); have hV:=M.mare; unfold population; positivity
  have hu:0≤levyC k 1 ε:=by have ht:=wheels_p (n:=k); have hz:=p0; have hp:=p1; unfold levyC θ_I; positivity
  have hc:0≤cZ:=(Real.exp_pos _).le
  have hg:0≤g:=by unfold g; positivity
  have pm(r s:Rock (mid P B))(hr:r∈S')(hs:s∈S'):
      0≤WR r s ∧ Strung Ω₀ (rateT tq (WR r s)) (radiusB x) Uq (g*HM r s) := by
    obtain ⟨f,pP⟩:=purseV V F Z U W H uF i M₀ a0 C oθ F' fP r s hr hs Qx Xc hM ha Qv X00' hpre_b po pe' vt
    obtain ⟨bf,bq,vv,vQ⟩:=currencyP V F Z U W H uF i M₀ a0 C oθ F' fP r s hr hs Qx Xc hM ha Qv X00' hpre_b po pe' vt
    unfold WR
    simp_rw [tFit]
    have p:=(pP.plus_l bq).plus_l vQ
    refine ⟨add_nonneg (add_nonneg f bf) vv,p.hand,p.spear,p.pay.trans ?_⟩
    let t:=A₀ r s
    rw [←show t=Haro.amt Xs.p.power i.1.val.1 r s from he ▸ rfl]
    exact curP i.1.val.1 Y.p _ r s F' fP Lφ rte Δp Zx ε QA hT hv hx
      (Real.exp_pos _).le pe' (sq_nonneg _) vt Q hx' hc
  have pc(tag:Bool)(r s:Rock (mid P B))(hr:r∈S')(hs:s∈S'):
      0≤WC tag r s ∧ Strung Ω₀ (rateT tq (WC tag r s)) (radiusB x) Uq
        (g*(Hcharged tag r s/2)) := by
    obtain ⟨fb,bq,vv,vQ⟩:=currencyPSame V F Z U W H uF i M₀ a0 C oθ F' fP
      r s hr hs Qx Xc hM ha Qv X00' hpre_b po pe' vt tag
    unfold WC
    rw [tFit]
    have h:=bq.plus_l vQ
    refine ⟨add_nonneg fb vv,h.hand,h.spear,h.pay.trans ?_⟩
    let A:=rawCrack tag F' r s
    let B:=rawCrack tag Fχ r s
    have ha0:0≤A:=sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> simp [fP]
    have hB:B=Lφ*A:=by
      unfold A B rawCrack
      simp_rw [mul_sum,Pi.smul_apply]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split <;> ring
    have hab:A≤B:=hB ▸ le_mul_of_one_le_left ha0 hT
    have hB0:0≤B:=ha0.trans hab
    have hl0:0≤levySame k A ε:=by unfold levySame; have hw:=wheels_p (n:=k); have hp:=p0; positivity
    have hl:levySame k A ε≤levyC k 1 ε*B := by
      calc
        _ ≤ levyC k A ε := by
          unfold levySame levyC θ_I
          have hp:=p1
          have hw:=wheels_p (n:=k)
          have hh:=p0
          gcongr
          · positivity
          · exact le_mul_of_one_le_left hh.le hp
        _ = levyC k 1 ε*A := by unfold levyC θ_I; ring
        _ ≤ _ :=mul_le_mul_of_nonneg_left hab hu
    have htc:=mul_le_mul_of_nonneg_left hl
      (show 0≤cZ*Zx*(Haro.amt Xs.p.power i.1.val.1 r s*hκ^2) from
        by positivity)
    have hAeq:A₀ r s=Haro.amt Xs.p.power i.1.val.1 r s:=he ▸ rfl
    have hq:0<Q^2:=sq_pos_of_pos hx'
    unfold Hcharged g Φy
    rw [←hAeq]
    -- No charged scalar price: enlarge by its already nonnegative
    -- mixed coefficient only to use exactly the original Phi_t envelope.
    apply le_trans _ (show _≤_ from ?_)
    · exact add_le_add_left (div_le_div_of_nonneg_right htc (by norm_num)) _
    · field_simp
      ring_nf
      have hAA:=hA r s
      positivity
  have pm1(r:Rock (mid P B))(hr:r∈S'):=sumsQ Ω₀ (radiusB x) S'
    (WR r) tq (fun s=>g*HM r s) (fun s hs=>(pm r s hr hs).1) (fun s hs=>(pm r s hr hs).2)
  have pm2:=sumsQ Ω₀ (radiusB x) S' (fun r=>∑ s∈S',WR r s)
    tq (fun r=>∑ s∈S',g*HM r s) (fun r hr=>(pm1 r hr).1) (fun r hr=>(pm1 r hr).2)
  have pc1(tag:Bool)(r:Rock (mid P B))(hr:r∈S'):=sumsQ Ω₀ (radiusB x) S'
    (WC tag r) tq (fun s=>g*(Hcharged tag r s/2))
    (fun s hs=>(pc tag r s hr hs).1) (fun s hs=>(pc tag r s hr hs).2)
  have pc2(tag:Bool):=sumsQ Ω₀ (radiusB x) S' (fun r=>∑ s∈S',WC tag r s)
    tq (fun r=>∑ s∈S',g*(Hcharged tag r s/2)) (fun r hr=>(pc1 tag r hr).1)
    (fun r hr=>(pc1 tag r hr).2)
  have pc3:=sumsQ Ω₀ (radiusB x) univ (fun tag=>∑ r∈S',∑ s∈S',WC tag r s)
    tq (fun tag=>∑ r∈S',∑ s∈S',g*(Hcharged tag r s/2))
    (fun tag _=>(pc2 tag).1) (fun tag _=>(pc2 tag).2)
  rw [tFit]
  have hp:=pm2.2.plus_l pc3.2
  refine ⟨add_nonneg pm2.1 pc3.1,hp.hand,hp.spear,hp.pay.trans ?_⟩
  have htotal:=allInputPrice Y.p i.1.val.1 Q hx'.le Fχ ht
  have hroot:∑ K:Finset (Dwell (mid P B)),tariff Y.p i.1.val.1 Q K*Fχ K≤Lφ*CC:=by
    refine le_trans _ (mul_le_mul_of_nonneg_left T_ (zero_le_one.trans hT))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro K _
    simp [Pi.smul_apply,mul_left_comm]
  -- Same disjoint full-mask sum, only restricted rock pairs, and no
  -- separate scalar/charged input allowance.
  calc
    _ ≤ g*(∑ r:Rock (mid P B),∑ s:Rock (mid P B),HM r s+
      (1/2:ℝ)*∑ tag:Bool,∑ r:Rock (mid P B),∑ s:Rock (mid P B),Hcharged tag r s) := by
      simp_rw [Finset.mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hg
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S') fun r _ _=>
          sum_nonneg fun s _=>hM0 r s)
        exact sum_le_sum fun r _=>sum_le_sum_of_subset_of_nonneg (subset_univ S') (fun s _ _=>hM0 r s)
      · simp_rw [Finset.mul_sum]
        apply sum_le_sum
        intro tag _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S') fun r _ _=>
          sum_nonneg fun s _=>hC0 tag r s)
        exact sum_le_sum fun r _=>sum_le_sum_of_subset_of_nonneg (subset_univ S') (fun s _ _=>hC0 tag r s)
    _ ≤ _ :=by
      unfold HM Hcharged A₀ g Φy
      have hb:=htotal.trans hroot
      simp_rw [mul_add,sum_add_distrib,mul_sum] at hb
      exact (mul_le_mul_of_nonneg_left hb hg).trans_eq (by ring)
end
end YM.CF.Oath.SameTag
