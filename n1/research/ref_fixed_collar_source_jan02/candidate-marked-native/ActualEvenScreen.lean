import ActualEvenBankerReal
import ActualEvenCohortReceipt
import ActualEvenRead
import YM.CF.Vp929.Pre.Screen
import YM.CF.Vp929.Contour.Paths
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
open YM.CF.Scree.EvenSource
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
variable (Q:β∈ Year R x)(hF:EvenCharged p' w.input K.j R.L.val h f F)
local notation "Ys'"=> Ys β F
local notation "Υ'"=> Xs β
local notation "F_"=> (Z.toLid.crew β Q).1
local notation "A0"=> (Z.toLid.choice Q (Location.gross_zero p' D f Z.start))
variable {Lz:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Orbit (Scree.mid m B)→Cipher (Scree.mid m B)}{Cp:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Raid (Scree.Dwell (Scree.mid m B))}
local notation "ℓ'"=> Ledge nₐ t (Scales.y SU.group R.L x)
local notation "UE" b:max=> EvenCharged p' w.input K.j R.L.val h b
local notation "Τ"=> Pair (Corr η)
variable {z:ℂ}{X:Pair (Corr (Scree.mid n B))}
-- plus & minus formula. From extended budgets on ± lights.
abbrev prePhiEven (Z:Cellar N0 o p p' c f ag Cg) (z:ℂ) (X:Pair (Corr (Scree.mid n B))) : Pair PZ:= Pair.cat (Banker.PhiEven Z z (Pair.plus X)) (Banker.PhiEven Z (star z) (Pair.minus X))
local notation "Ψ"=> prePhiEven Z

variable {b:ℂ→ℂ}{A₁:ℂ→Pair (Corr (Scree.mid n B))}{S:Set ℂ}
structure PresentEven (S:Set ℂ) (b:ℂ→ℂ)(X:ℂ→Τ) (s:ℝ) (m:ℕ) (t:ℝ) (x:ℝ) (h:ℝ) (p':BudgetPoint) :Prop where
 beta : DifferentiableOn ℂ b S
 corr : HoloCorr S X
 merit :∀ z∈S,b z∈ Ledge m t (Scales.y SU.group R.L x) ∧ Both (EvenCharged p' w.input K.j R.L.val h s) (X z)

open Fixed.Voltage
lemma enjoyEven {v v':ℝ}(q:Location.grossEven (h:=h) p' v F)(a:v≤v'):
    Location.grossEven (h:=h) p' v' F:=by
  obtain ⟨⟨f,g,k⟩,t⟩:=q.1
  obtain ⟨⟨ff,gg,kk⟩,tt⟩:=q.2
  exact ⟨⟨⟨f,g,fun i=>(k i).trans a⟩,t⟩,⟨⟨ff,gg,fun i=>(kk i).trans a⟩,tt⟩⟩
lemma paintedEven(z:ℂ)(F:ℂ→ Corr η) (u:DifferentiableOn ℂ b S) (L:IsOpen S)(h1:∀ z∈S,b z∈ℓ' ∧ Location.grossEven (h:=h) p' f (F z))(h0:∀ i U,DifferentiableOn ℂ (fun z=>(F z).1 i U) S)(hv:∀ i U,DifferentiableOn ℂ (fun z=>(F z).2 i U) S): ∀ i O U,DifferentiableOn ℂ (fun z=> Banker.PhiEven Z (b z) (F z) i O U) S := by
 let T':ℂ→ Corr η:= S.indicator F; have t z p : T' z = F z:= Set.indicator_of_mem p F; let Hg(z:ℂ): Location.grossEven (h:=h) p' f (T' z):=by by_cases hp:z∈S; rw [t _ hp]; exact (h1 z hp).2; rw [show T' z=0 from Set.indicator_of_notMem hp _]; exact ⟨EvenIncX.ofNeutral (Location.gross_zero p' D f Z.start).1, EvenDark.ofNeutral (Location.gross_zero p' D f Z.start).2⟩
 intro i O U; apply (Banker.analyticEven Z M S L b u (fun x hx=>(h1 x hx).1) T' Hg (fun i V=> (h0 i V).congr fun x p=> by rw [t _ p]) (fun i V=> (hv i V).congr fun x p=> by rw [t _ p]) i O U).congr; intro x p; rw [t _ p]
variable {s:ℝ}
local notation "Bp" s:max=> PresentEven (w:=w) (K:=K) S b A₁ s nₐ t x h p'
lemma PresentEven.applied (A:Bp s)(v:2*s≤f)(L:IsOpen S): Sees S fun z=> Ψ (b z) (A₁ z):= by
 let T:=fun z hz=> (by simpa only [two_mul] using grossEven_pm (A.merit z hz).2 : Location.grossEven (h:=h) p' (2*s) (Pair.plus (A₁ z)) ∧ Location.grossEven (h:=h) p' (2*s) (Pair.minus (A₁ z)))
 let H(i O U): DifferentiableOn ℂ (fun z=>Banker.PhiEven Z (b z) (Pair.plus (A₁ z)) i O U) S:=paintedEven 0 _ A.beta L (fun z hz=>⟨(A.merit z hz).1,enjoyEven (T z hz).1 v⟩) (fun j x=> (A.corr.1 j x).1) (fun j x=> (A.corr.2 j x).1) i O U
 intro i O U; apply holo_cat (H i O U) (g:=fun z=> Banker.PhiEven Z (star (b z)) (Pair.minus (A₁ z)) i O U); exact paintedEven 0 _ (beam_diff L A.beta) (L.preimage Complex.continuous_conj) (fun z hz=>⟨LedgeS_star ((A.merit _ hz).1),enjoyEven (T _ hz).2 v⟩) (fun j x=> (A.corr.1 j x).2) (fun j x=>(A.corr.2 j x).2) i O U
lemma echoEven (β:ℝ)(F:Corr (Scree.mid n B)): Ψ β (F,0)=(Banker.PhiEven Z (β:ℂ) F,0):= by apply Pair.ext_pm <;> simp [prePhiEven] <;> simp [Pair.plus,Pair.minus]
lemma PMBillEven {z:ℂ}(hz:z∈ ℓ')(X: Pair (Corr (Scree.mid n B)))(hx:Both (fun F=>EvenCharged p' w.input K.j R.L.val h s F) X)(v:2*s≤f) : Both (fun x=>∃ T:Kx, Harvest p h κ 1 x T) (prePhiEven Z z X):= by
 have hpm:=grossEven_pm hx
 have e:s+s≤f:=by simpa only [two_mul] using v
 obtain ⟨A,vA⟩:=Banker.HoistedEven Z (enjoyEven hpm.1 e) M hz
 obtain ⟨B,vB⟩:=Banker.HoistedEven Z (enjoyEven hpm.2 e) M (LedgeS_star hz)
 refine ⟨?_ ,?_ ⟩
 · obtain e:= hoistScale ((2:ℂ)⁻¹) (hoistAdd vA _ _ vB); rw [show ‖(2:ℂ)⁻¹‖*(1+1:ℝ)=1 from by norm_num] at e; exact ⟨_,e⟩
 have H:= hoistScale (-1:ℂ) vB; rw [norm_neg,norm_one,neg_one_smul,one_mul,one_smul] at H; have V:= hoistScale ((2*Complex.I)⁻¹) (hoistAdd vA _ _ H); rw [← sub_eq_add_neg,norm_inv,norm_mul,Complex.norm_I,mul_one] at V; rw [show ‖(2:ℂ)‖⁻¹*(1+1:ℝ)=1 from by norm_num] at V; exact ⟨_,V⟩
end Focus
end Pitching
end YM.CF.Py.Rate
