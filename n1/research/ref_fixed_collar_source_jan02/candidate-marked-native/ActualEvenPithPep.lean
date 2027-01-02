import ActualEvenPithSnow
import ActualEvenArms
import YM.CF.Bake.Pep
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Jade.EvenSource
open YM.CF.Jade YM.CF.Girt.EvenSource YM.CF.Stake.EvenSource YM.CF.Vow.EvenSource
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
variable (F:Pilot)(Z:Pluck R) (I: Stake.Isle){σ:ℝ}(Q: Tun I Z F σ){H:Muster G S x d T}
variable {U:Grasp V.U B d}{W:GivenX V U}{X: GramM (mid N B)}{Y: GramM (mid P B)}(M: Sheep V U W G Y.J X.J (k+2) n A)(P_:∀ X: Support (Domain P B),Lend P B d X)
variable {r:ℕ}
variable (w':Hive.Vista U Y.J.M Y.J.P P_ (k+2) M.q ((Fintype.card Play:ℝ)*t) M.lot M.tone)
variable (V_:ℝ)
local notation "Φ"=> F.hat R x
variable(Y1: Monk SU.group S)
-- Rflare independent of Y except Bravo, discounted pref before.All
variable {a A' ε b α γ:ℝ}{q q':Chi}{u u0 s:ℝ}(ε':Fend V H M Z F q Y.p X.p γ α j l r)
variable{G₀:Scree.Loom (mid N B)}{G₁:Scree.Loom (mid P B)}(D_: Girt.EvenSource.BaseEven U G Y G₀ G₁ q' u)(L0: StageP V H Y X U)
variable (k₀ k₁:ℕ)(s0:ℝ)(A_: Roof (mid N B) s s0 k₀ G₀)(A₁: Roof (mid P B) s s0 k₁ G₁)(heV:k₀+k₁ ≤ radiusB x)(pV:1<I.fine)(k_W:5*Y.p.B +4≤10*radiusB x)(η':l≤18)(ss:s ≤ s0)(tK:s0 < d)(hT:0 < s) (pT:0<u)(hU:u< firstRadius SU.group)
variable (Uq:(j+110)*radiusB x+14 ≤ r) (pQ:2*((j+5)*radiusB x) ≤ r)(ht:0 ≤ V_)(hY:Y.p.order=k)(pX:X.p.order=k)(hK:radiusB x ≤ X.p.B)
variable (P_B:Stake.PondP V F x s u j l (k+2)) (K0: Troupe S r (Words S))(P0: Eire.Ride S)
open Plume
open Nor
variable {c vL:ℝ}(Pz: Folk S r (Words S)→ Track (Eire.Ride S) ℝ)
open scoped Classical
variable {γ':ℝ}
variable (h0:vL=(tolQ X.p).supportExponent+γ')(uQ:X.p.B=radiusB x)(p0:0<γ')
local notation "Ue"=> Troupe S r (Words S) → Palot.leaf (Site (Domain N B)) → Raid (LeanV (Single (mid N B)))
local notation "Ωe"=> Troupe S r (Words S) → Palot.leaf (Site (Domain N B)) → Orbit (mid N B) → Cipher (mid N B)
-- Ribbon vector measured local Aux Proto.SP.Anchor.Norin. Does not assume vacuum.
open Vow Bake
variable (KcV:Troupe S r (Words S) → Palot.leaf (Site (Domain N B)) → Raid (LeanV (Single (mid N B))))(F':Troupe S r (Words S) → Palot.leaf (Site (Domain N B)) → Orbit (mid N B) → Cipher (mid N B))(Pinc: GroVEven V F Z M P_ w' ε' D_ KcV F' V_ c γ')
local notation "Zκ"=> pence_v X.p KcV V_
local notation "Zp"=> cone_f F'
 
variable {vS wS:ℝ}(vs:vS<s)(wp:0<wS)(vw:wS<u)(hB:∀ (Q: Monk SU.group S), ‖Q.z‖≤ F.hat R x→ Chir Q x→ Bell S Q x T H.trot H.room H.post H.beta vS wS)(u_B:3 ≤ X.p.B)
include L0 Pinc A_ A₁ ss tK heV vs wp vw hB
private lemma tempoEven(Aep:Ids (mid N B))(i:Troupe S r (Words S))(z:(cook S i.toLeft).flags=∅)(X:Aura (mid N B))(A: Orbit (mid N B)):F' i X A= F' i X (A.1,Aep):= Salt.EvenSource.civ A.2 D_ ε' L0 P_ w' A_ A₁ (by omega) (ss.trans tK.le) vs wp vw hB i _ A.1 (F' i X) (Pinc.quiet i X).toLullEven z Aep -- tune
lemma pepEven: Bake.Turf (nixV (cone_f F')):=by
 intro i W A; unfold nixV cone_f; rw [Finset.sum_apply,Finset.sum_apply]; refine sum_congr rfl fun j u=>?_ ; exact tempoEven V F Z M P_ w' V_ ε' D_ L0 _ _ _ A_ A₁ heV ss tK KcV F' Pinc vs wp vw hB A j (mem_filter.mp u).2 i W
include ht u_B
lemma spiceEvenX(i:Aura (mid N B)): EvenMedal X.p i.val ∅ ((nixV (cone_f F')) i) V_ ((nixV (pence_v X.p KcV V_)) i):=by
 let U:Ids (mid N B):= Classical.choice inferInstance; refine EvenMedal.sumP _ _ _ fun j q=>?_ ; let R':=Pinc.quiet j i; have he:= (mem_filter.mp q).2
 rw [show F' j i=oV (fun V=> F' j i (V,U)) from funext fun w=>tempoEven V F Z M P_ w' V_ ε' D_ L0 _ _ _ A_ A₁ heV ss tK KcV F' Pinc vs wp vw hB U j he i w]; exact rimREven (Salt.EvenSource.rentB U D_ ε' L0 P_ w' A_ A₁ (by omega) (ss.trans tK.le) vs wp vw hB j (Stilo.beamH i.val) (F' j i) he (KcV j i) R' u_B (Pinc.grace j i) (knotD i) (bay_beam _ |>.symm) _) ht -- tune
private lemma barkEven(i:Troupe S r (Words S))(D: Support (Domain N B))(z:(cook S i.toLeft).flags=D)(g:D.Nonempty)(R:Aura (mid N B))(l:D ⊆ R.val): Firm X.p R.val D (F' i R) ∧ EvenMedal X.p R.val D (F' i R) V_ (taxV X.p KcV V_ R i):=by
 let q:Force (mid N B):= ⟨(knotD R,D),g,l⟩; apply rimPEven (D':=q) _ ht; exact Salt.EvenSource.lease D_ ε' L0 P_ w' A_ A₁ (by omega) (ss.trans tK.le) vs wp vw hB i _ (F' i R) q z.symm ((bay_beam _).symm) (KcV i R) (Pinc.grace i R) (Pinc.quiet i R) u_B _ -- χ product tax defin compare
lemma spiceEvenF : Vow.EvenSource.EvenArmsK X.p (cone_f F') (pence_v X.p KcV V_) V_:=by
 let P:= barkEven V F Z M P_ w' V_ ε' D_ L0 _ _ _ A_ A₁ heV ss tK ht KcV F' Pinc vs wp vw hB u_B
 refine ⟨fun i D u v=> EvenMedal.sumP _ _ _ fun j t=>(P j D (mem_filter.mp t).2 u i v).2,fun i D u v=>?_⟩
 refine ⟨fun w=>sum_eq_zero (fun j q=>(P j D (mem_filter.mp q).2 u i v).1.readV w),fun i' p=>?_⟩; unfold cone_f at p; rw [Finset.sum_apply] at p; obtain ⟨l,w,t⟩:= exists_ne_zero_of_sum_ne_zero p; exact (P l D (mem_filter.mp w).2 u i v).1.litK i' t
end YM.CF.Jade.EvenSource
