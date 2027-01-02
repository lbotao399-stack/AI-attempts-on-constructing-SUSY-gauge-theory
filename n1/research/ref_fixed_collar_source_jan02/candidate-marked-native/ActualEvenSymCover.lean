import ActualEvenSymMesh
import YM.CF.Ione.Cover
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
open Bake Lilt Rue Trees
variable (R E:RegBudget n)(F:Pax n)(K:Cusp n)
local notation "T0"=> Sweep n
local notation "Γ"=> (plight_C n)
local notation "Hz"=> Scree.Hub n
lemma spinEven (F:RegBudget n)(p:EvenIncX (fun _=>False) F P h a)(q:Sym_P F):EvenIncX Utrue F P h a:=by
 refine ⟨p.weight,fun i _ U g X V=>?_⟩; let s:=suit_Y i; have ht(x): s (suit_Y i⁻¹ x)=x:=by unfold s; rw [moon_Y,inv_mul_cancel,toon_Q]
 rw [←show FrameR i U _= _ from rfl]; rw [tama i _ g,←congrFun (congrFun (q i) X) V]; exact (ht _).symm -- tune syntax
lemma thinEven (x:ℝ)(u:EvenIncX (fun _=>False) R P h a):EvenIncX (fun _=>False) (x • R) P h (|x| * a):=by
 obtain ⟨V,v,t⟩:=u.weight; refine ⟨⟨fun i=> |x| * V i,fun i=>scaleEven P (v i) x,fun i=>?_⟩,fun _ v=>v.elim⟩
 apply le_trans _ (mul_le_mul_of_nonneg_left (t i) (abs_nonneg _)); rw [mul_sum]; apply le_of_eq; apply sum_congr rfl; intro j _; split; exact mul_left_comm _ _ _; simp -- tune
lemma tonEven (F:T0→ RegBudget n)(g:T0→ℝ)(p:∀ i, EvenIncX (fun _=>False) (F i) P h (g i))(z:Finset (Sweep n)): EvenIncX (fun _=>False) (∑ i∈z,F i) P h (∑ i∈z,g i):=by
 induction z using Finset.induction_on with
 | empty=> rw [sum_empty,sum_empty]; refine ⟨⟨0,fun i=>EvenPressB.ofNeutral (Vale.rinse ..),fun i=>?_⟩, fun _ v=>v.elim⟩; simp [BudgetPoint.mass]
 | insert i x v h=> rw [sum_insert v,sum_insert v]; exact incEvenAdd (p i) h
lemma harpEven(p:EvenIncX (fun _=>False) R P h a):EvenIncX (fun _=>False) (numbD R) P h a:=by obtain ⟨F,u,z⟩:=p.weight; exact ⟨⟨F,fun i=> postEven P (u i),z⟩, fun _ v=> v.elim⟩
lemma cupEven (p:EvenIncX (fun _=>False) R P h a)(v:Sym_P (numbD R))(t:0 ≤ h): EvenIncX Utrue (writ_E R) P h (wren_K P.order P.power*a):=by
 refine spinEven P _ ?_ (spin_E R); have hx:numbD R+tree_C R=R:= funext fun i=>funext fun j=>sub_add_cancel ..
 nth_rw 1 [←hx]; rw [writ_k,sure_c _ v, wren_K,add_mul,one_mul]; refine incEvenAdd (?_:EvenIncX (fun _=>False) (numbD R) P h a) ?_ -- tune
 · exact harpEven P R p
 let K:= terra_C P.order P.power*a; let Z:= tree_C R
 have hu:= tonEven P (F:=fun s:T0=>base_Q s Z) (g:=fun _=>K) (fun i=> earthEven P i p t) univ
 have hp:= thinEven P _ (plight_C n) hu; rw [abs_of_pos (envy n),sum_const,card_univ,nsmul_eq_mul,feed] at hp; exact hp -- tune
end YM.CF.Ione.EvenSource
