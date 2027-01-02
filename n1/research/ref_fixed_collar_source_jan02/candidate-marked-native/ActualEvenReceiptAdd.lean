import ActualEvenAnchorSum
import ActualEvenMigrate
import ActualEvenMixedSir
set_option autoImplicit false
noncomputable section
namespace YM.CF.Larch.EvenSource
open YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree
open Scree Vow Bake Rue
open scoped BigOperators Classical
variable {n:Side}{p:BudgetPoint}{Q:Sweep n→Prop}{E F:RegBudget n}{h a b:ℝ}
lemma incEvenAdd (u:EvenIncX Q E p h a)(v:EvenIncX Q F p h b):
    EvenIncX Q (E+F) p h (a+b):=by
  obtain ⟨⟨A,hA,cA⟩,sA⟩:=u
  obtain ⟨⟨B,hB,cB⟩,sB⟩:=v
  refine ⟨⟨A+B,fun x=>propEvenAdd p x (hA x) (hB x),fun x=>?_⟩,fun s hs U hU X V=>?_⟩
  · have e(i:Hub n):(if x=i.val.1 then p.mass i.val.2 ((A+B) i) else 0)=
        (if x=i.val.1 then p.mass i.val.2 (A i) else 0)+
        (if x=i.val.1 then p.mass i.val.2 (B i) else 0):=by
        by_cases z:x=i.val.1 <;> simp [z,BudgetPoint.mass,mul_add]
    simp_rw [e,sum_add_distrib]
    exact add_le_add (cA x) (cB x)
  · simp only [Pi.add_apply,map_add,sA s hs U hU X V,sB s hs U hU X V]

variable {K L:Cusp n}{A B:Aura n→ℝ}
lemma anukEvenAdd (u:AnukEven K A p h)(v:AnukEven L B p h):
    AnukEven (K+L) (A+B) p h:=
  ⟨add_nonneg u.1 v.1,fun i D hd hD=>(u.2 i D hd hD).plus (v.2 i D hd hD)⟩

lemma expEvenAdd (V:Pane n):exponentL p (E+F) V=exponentL p E V+exponentL p F V:=by
  unfold exponentL numbE
  rw [←sum_add_distrib]
  exact sum_congr rfl fun i _=>by
    by_cases hi:pingS p.threshold i.val.2 V <;> simp [hi,Set.indicator_of_mem,Set.indicator_of_notMem]

lemma tallEvenAdd (N:ℕ)(w:ℝ)(x:Seat n):
    tallB (A+B) N w x=tallB A N w x+tallB B N w x:=by
  simp only [tallB,Pi.add_apply,add_mul,sum_add_distrib]
end YM.CF.Larch.EvenSource
