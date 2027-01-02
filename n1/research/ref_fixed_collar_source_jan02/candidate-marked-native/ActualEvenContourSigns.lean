import ActualEvenMedal
import ActualEvenPhaseReceipts
import YM.CF.Vp929.Contour.Signs
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator ComplexConjugate
open Forge Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Vow Salt
open Ione Beau Haro Cascade
open scoped Mew
open Mew
variable {X Y:Type*}{n:Side}{P:BudgetPoint}{h v w:ℝ}{F:RegBudget n}{K:ForceBudget n}{t:Cusp n}
namespace Display
open Jet YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource
variable {H:Submodule ℝ (X→ℝ)}{A:Type}[NormedAddCommGroup A][NormedSpace ℝ A]{L:X→tangD n→ℂ}{V:X→A→ℂ}
variable (A0:Scree.Hub n){Z:X→InkD n}{W:X→ Copy n}(J:Force n)(Y D:Support (More n))(T:Set (Pane n))(u:0 < h)

local notation "D'"=> Finset (Dwell n)
include u
lemma rollsEven (p: regPrice (Rink P A0.val.2) H Z P): Display H (fun x=> EvenPressB P A0 (Z x) h):=by
 let V:=Rink P A0.val.2; let o:= A0.val.1; let F(U:V)(i:D')(x:X):= fun d:tangD n=> crumb (Z x (increment U.val d)).val i
 refine (drug (fun i=> Display.sup fun u:V=>Display.signs (L:=F u i) o (p u.val u.prop i)) (fun (_:Unit)=> Scree.tariff P o h) (fun _ i=>by unfold Scree.tariff; positivity)).hull _ ?_
 rintro x ⟨c',v⟩ b; refine ⟨fun k=> ?_, fun ⟨g,r,h'⟩=> {v with worth:=⟨g,fun i=>(r i).1,fun U vT i=> (r i).2 ⟨U,vT⟩,h' ()⟩}⟩; obtain ⟨c,h,f,v⟩:=k.worth; exact ⟨c,fun i=> ⟨h i,fun t=> f _ t.prop i⟩,fun _=> v⟩
lemma rarestEven (p:markPrice H W P (Fink P (J.val.1.val.2 \ J.val.2)) (fun U d=> increment U.1 (openG P J.val.2 d))) : Display H (fun x=> EvenForceB P J (W x) h):=by
 let V:= Fink P (J.val.1.val.2\J.val.2); let o:= J.val.1.val.1; let F(U:V)(i:D')(x:X):= fun d:tangD n=> crumb (W x (increment U.val.1 (openG P J.val.2 d),U.val.2)).val i
 refine (drug (fun i=> Display.sup fun u:V=>Display.signs (L:=F u i) o (p u.val u.prop i)) (fun (_:Unit)=> Scree.tariff P o h) (fun _ i=>by unfold Scree.tariff; positivity)).hull _ ?_
 rintro x ⟨c',v⟩ b; refine ⟨fun k=> ?_, fun ⟨g,r,h'⟩=> {v with costP:=⟨g,fun i=>(r i).1,fun U vT i=> (r i).2 ⟨U,vT⟩,h' ()⟩}⟩; obtain ⟨c,h,f,v⟩:=k.costP; exact ⟨c,fun i=> ⟨h i,fun t=> f _ t.prop i⟩,fun _=> v⟩
open Wray
lemma awardEven (p:∀ T:Support (More n),D⊆T→ markPrice H W P (Fink P (Y\D)) (fun U d=>pressQ P T U.1 d)) : Display H (fun x=> EvenMedal P Y D (W x) h):=by
 let V:= Fink P (Y\D); let I':= ↥V × { T:Support (More n)// D⊆T}; let F(U:I')(i:D')(x):= fun d:tangD n=> crumb (W x (pressQ P U.2.val U.1.val.1 d,U.1.val.2)).val i
 refine (drug (fun (i:D')=> Display.sup fun j:I'=> tins (k:=P.order) (V:=F j i) 0 (p j.2.val j.2.prop j.1.val j.1.prop i)) (fun (_:Unit) i=> stake h i) (fun _ i=>by unfold stake; positivity)).hull _ ?_
 rintro x ⟨c',v⟩ b; refine ⟨fun k=> ?_, fun ⟨g,r,h'⟩=> ⟨v.toEvenTheme,g,fun i=> (r i).1,?_,h' ()⟩⟩
 · obtain ⟨c,h,f,v⟩:=k.pays; exact ⟨c,fun i=>⟨h i,fun j=> (f j.1.val j.1.prop j.2.prop).haveP i⟩,fun _=> v⟩
 intro U u T d; obtain ⟨k,t,p,_⟩:=v.pays; exact ⟨(p U u d).own,fun i=> (r i).2 (⟨U,u⟩,⟨T,d⟩)⟩

end Display
end YM.CF.Py.Rate
