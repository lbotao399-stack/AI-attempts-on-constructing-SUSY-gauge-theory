import ActualEvenSymTape
import YM.CF.Ione.Mesh
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Ione.EvenSource
open YM.CF.Ione YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource YM.CF.Larch.EvenSource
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
open Jet Yaw Nor Prism Font Push.AbsoluteSums Wray
variable{n:Side} {P: BudgetPoint}{x y a b h c d:ℝ}{k m:ℕ}
local notation "DN"=>tangD n
local notation "E'"=>SU.group
variable {X D Y Z:Support (More n)}
open Vow Salt
variable (P:BudgetPoint)(s:Sweep n)
local notation "Ta"=> actY s
local notation "HQ"=> (hail_Q s).val
local notation "Φg"=> (Finset (Dwell n))
open Vow Larch
variable {F G:InkD n}{X Y: Scree.Hub n}
lemma postEven (p:EvenPressB P X F h a): EvenPressB P X (deadP ∘ F) h a:=by
 obtain ⟨x,v,t,j,G,u,T,w⟩:=p; refine ⟨fun i j p=>congrArg deadP (x _ _ p),fun i=>?_,t.sub ((peek_P 2).measurable.comp t),fun i v=>?_,G,u,fun i p j=>?_,w⟩ -- Flour.sub via sub_eq
 · simp only [Function.comp_apply,deadP,sub_eq_add_neg]; apply (v i).add; have hp: -(wage_Q 2 (F i)).val=(-1:ℝ) • (wage_Q 2 (F i)).val:=by rw [neg_smul,one_smul]
   change Flour _ (-(wage_Q 2 (F i)).val); rw [hp]; exact (worthS 2 _ _ (v i)).rsmul _ -- tune placeholders
 · simp only [Function.comp_apply,j]; exact dead_v ..
  -- opacity
 · simp only [Function.comp_apply,skid_X]; split; exact hail (by rw [norm_zero]; exact u j); exact T i p j -- indentation
lemma scaleEven (p:EvenPressB P X F h a)(v:ℝ): EvenPressB P X (v • F) h (|v| *a):=by
 obtain ⟨x,f,t,g,A,u,T,w⟩:=p; refine ⟨fun i j p=>congrArg (fun c:Cipher n=>v•c) (x _ _ p),fun i=>(f i).rsmul _,measurable_const.smul t,fun i y=> (congrArg (v • ·) (g i y)).trans (map_smul ..).symm,(fun i=> |v| *A i),fun i=>mul_nonneg (abs_nonneg _) (u i),fun i h y=> skills ?_,?_⟩
 · exact (skin (T i h y)).smul v
 simp_rw [mul_left_comm _ |v|,←mul_sum]; exact mul_le_mul_of_nonneg_left w (abs_nonneg _)
variable {R E:RegBudget n}
lemma earthEven (p:EvenIncX (fun _ :Sweep n=>False) E P h a)(v:0≤h): EvenIncX (fun _=>False) (base_Q s (tree_C E)) P h (terra_C P.order P.power*a):=by
 obtain ⟨F,p,j⟩:=p.weight; let H:= terra_C P.order P.power
 refine ⟨⟨fun i=> H*F (moveHub s i),fun i=>?_ ,fun i=>?_⟩,fun _ t=>t.elim⟩
 · unfold H terra_C; dsimp only; rw [mul_assoc]; exact consumeEven P s _ _ (p _) v -- supply args
 apply le_trans _ (mul_le_mul_of_nonneg_left (j ((boxA s).symm i)) (lucre ..)); rw [mul_sum]; conv_rhs=>rw [←Equiv.sum_comp (scope_q s)] -- direction occurrence
 apply le_of_eq; apply sum_congr rfl; intro j _; change ite _ _ _=_; split_ifs with v p h
 · have hp:= mold_q P s j; unfold BudgetPoint.mass; rw [show coverNumber _ (scope_q s j).val.2= _ from glow_q s P.B j.val.2]; change (Trees.currency P.B P.supportExponent j.val.2)*(H*F _)=H*(Trees.currency _ _ _* F (moveHub s j)); ring
 · exact False.elim (p (congrArg (boxA s).symm v))
 · exact False.elim (v ((boxA s).symm.injective h))
 rw [mul_zero]
end YM.CF.Ione.EvenSource
