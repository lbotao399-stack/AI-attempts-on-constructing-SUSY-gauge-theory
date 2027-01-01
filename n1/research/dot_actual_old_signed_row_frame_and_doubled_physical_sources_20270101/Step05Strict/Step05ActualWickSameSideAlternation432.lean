import Step05ActualFirstHeldComparisonPhysicalSidecar432

/-! Literal original actualWickState. Continued same-side covariance
is skew, even though cross-side ordered covariances need not be.
Adjacent same-side swaps therefore give the exact exterior sign.
This permits an actual comparison mode ordering different from its
canonical author basis, without guessing any missing branch. -/
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
open CliffordAlgebra
variable {S V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => ExteriorAlgebra ℂ V

def actualWickState (u:S→V)(d:S→Module.Dual ℂ V):List S→Ext
  | []=>1
  | i::rest=>ι Q0 (u i)*actualWickState u d rest+
      contractLeft (Q:=Q0) (d i) (actualWickState u d rest)

def actualWickLetterAction432 (v:V)(d:Module.Dual ℂ V)(x:Ext):Ext:=
  ι Q0 v*x+contractLeft (Q:=Q0) d x

theorem actualWickExteriorLeftAnti432(v w:V)(x:Ext):
    ι Q0 v*(ι Q0 w*x)+ι Q0 w*(ι Q0 v*x)=0:=by
  rw [←mul_assoc,←mul_assoc,←add_mul,ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

theorem actualWickLetterActionCAR432 (v w:V)(d e:Module.Dual ℂ V)(x:Ext):
    actualWickLetterAction432 v d (actualWickLetterAction432 w e x)+
      actualWickLetterAction432 w e (actualWickLetterAction432 v d x)=
      (d w+e v) • x:=by
  simp only [actualWickLetterAction432,mul_add,map_add,contractLeft_ι_mul,add_smul]
  rw [contractLeft_comm (Q:=Q0) d e x]
  have h:=actualWickExteriorLeftAnti432 v w x
  rw [eq_neg_of_add_eq_zero_left h]
  abel

theorem actualWickStateAdjacentSwap432(u:S→V)(d:S→Module.Dual ℂ V)
    (i j:S)(l:List S)(h:d i (u j)+d j (u i)=0):
    actualWickState u d (i::j::l)= -actualWickState u d (j::i::l):=by
  apply eq_neg_of_add_eq_zero_left
  change actualWickLetterAction432 (u i) (d i)
      (actualWickLetterAction432 (u j) (d j) (actualWickState u d l))+
    actualWickLetterAction432 (u j) (d j)
      (actualWickLetterAction432 (u i) (d i) (actualWickState u d l))=0
  rw [actualWickLetterActionCAR432,h,zero_smul]

theorem actualWickStateAdjacentSwapPrefix432(u:S→V)(d:S→Module.Dual ℂ V)
    (pre l:List S)(i j:S)(h:d i (u j)+d j (u i)=0):
    actualWickState u d (pre++i::j::l)= -actualWickState u d (pre++j::i::l):=by
  induction pre with
  | nil=>exact actualWickStateAdjacentSwap432 u d i j l h
  | cons a pre ih=>
    simp only [List.cons_append,actualWickState,ih,mul_neg,map_neg,neg_add]

theorem actualWickStateRepeatedAdjacent432(u:S→V)(d:S→Module.Dual ℂ V)
    (pre l:List S)(i:S)(h:d i (u i)=0):
    actualWickState u d (pre++i::i::l)=0:=by
  have h' := actualWickStateAdjacentSwapPrefix432 u d pre l i i (by rw [h,add_zero])
  have hadd:actualWickState u d (pre++i::i::l)+actualWickState u d (pre++i::i::l)=0:=
    eq_neg_iff_add_eq_zero.mp h'
  have htwo:(2:ℂ) • actualWickState u d (pre++i::i::l)=0:=by simpa [two_smul] using hadd
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

end XuGap.ActualWickOrderedRecords851
#print axioms XuGap.ActualWickOrderedRecords851.actualWickLetterActionCAR432
#print axioms XuGap.ActualWickOrderedRecords851.actualWickStateAdjacentSwapPrefix432
#print axioms XuGap.ActualWickOrderedRecords851.actualWickStateRepeatedAdjacent432
