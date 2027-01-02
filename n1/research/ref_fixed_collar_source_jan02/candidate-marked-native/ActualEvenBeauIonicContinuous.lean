import ActualEvenBeauPrice
import ActualEvenFilmPhaseSplit
import YM.CF.Pso.Wage
import YM.CF.Pso.Tide
set_option autoImplicit false
noncomputable section
namespace YM.CF.Beau.EvenSource
open YM.CF.Beau YM.CF.Ione YM.CF.Ione.EvenSource YM.CF.Scree.EvenSource
open Skye Scree RG Lat SU Vow Larch MeasureTheory Finset
open scoped BigOperators Classical
variable {n:Side}
abbrev projectedReg (F:RegBudget n):RegBudget n:=fun i V=>phasePlus (F i V)
abbrev chargedReg (F:RegBudget n):RegBudget n:=fun i V=>phaseMinus (F i V)

lemma aoraPhase(P:BudgetPoint)(L:ℕ)(F:RegBudget n):
    aora P L (projectedReg F)=aora P L F:=by
 unfold aora projectedReg
 rw [cryPhasePlus]

lemma trucePhase(P:BudgetPoint)(R:PathData SU.group)(q:Clip)(L:ℕ)(T:Ids n)(F:RegBudget n):
    truce P R q L (projectedReg F) T=truce P R q L F T:=by
 unfold truce
 rw [aoraPhase,show cry_H (projectedReg F)=cry_H F from cryPhasePlus F]

lemma headPhase(F:RegBudget n):
    head_L F=head_L (projectedReg F)+chargedReg F:=by
 funext i V
 change F i V-wage_Q 0 (F i V)=phasePlus (F i V)-wage_Q 0 (phasePlus (F i V))+phaseMinus (F i V)
 have hs:=congrFun (congrFun (cryPhasePlus F) i) V
 change wage_Q 0 (phasePlus (F i V))=wage_Q 0 (F i V) at hs
 calc
   _ = (phasePlus (F i V)+phaseMinus (F i V))-wage_Q 0 (F i V) :=
      congrArg (fun t=>t-wage_Q 0 (F i V)) (phase_decompose (F i V)).symm
   _ = _ := by rw [hs]; abel

lemma brolPhase(P:BudgetPoint)(R:PathData SU.group)(q:Clip)(L:ℕ)(F:RegBudget n):
    brol P R q L F=brol P R q L (projectedReg F)+chargedReg F:=by
 unfold brol
 dsimp only
 rw [show cry_H (projectedReg F)=cry_H F from cryPhasePlus F,aoraPhase,headPhase F]
 abel

variable {C:Type}[TopologicalSpace C]
variable (P:BudgetPoint){h x:ℝ}(hp:1≤h)(L:ℕ)(F:C→RegBudget n)(qF:LampF F)
variable (uF:∀ c,EvenIncX Utrue (F c) P h x)
lemma phaseLamp:LampF (fun c=>projectedReg (F c)):=fun i V=>phasePlus_continuous.comp (qF i V)
lemma sipEven:Continuous fun c=>aora P L (F c):=by
 let G c:=projectedReg (F c)
 have hG:∀ c,IncX Utrue (G c) P h x:=fun c=>(uF c).projectNeutral (zero_le_one.trans hp)
 have hC:=Beau.sipX P hp L G (phaseLamp F qF) hG
 simpa only [G,aoraPhase] using hC
lemma moteEven(R:PathData SU.group)(q:Clip):LampF (fun c=>brol P R q L (F c)):=by
 let G c:=projectedReg (F c)
 have hG:∀ c,IncX Utrue (G c) P h x:=fun c=>(uF c).projectNeutral (zero_le_one.trans hp)
 have hC:=Beau.mote_e P R hp L G (phaseLamp F qF) hG q
 intro i V
 rw [show (fun c=>brol P R q L (F c) i V)=fun c=>brol P R q L (G c) i V+chargedReg (F c) i V from funext fun c=>congrFun (congrFun (brolPhase P R q L (F c)) i) V]
 exact (hC i V).add (phaseMinus_continuous.comp (qF i V))
lemma calfEven(R:PathData SU.group)(q:Clip)(T:Ids n):PointK (fun c=>truce P R q L (F c) T):=by
 let G c:=projectedReg (F c)
 have hG:∀ c,IncX Utrue (G c) P h x:=fun c=>(uF c).projectNeutral (zero_le_one.trans hp)
 have hC:=Beau.calf_X P R T hp L G (phaseLamp F qF) hG
 intro i D V
 simpa only [G,trucePhase] using hC i D V
end YM.CF.Beau.EvenSource
