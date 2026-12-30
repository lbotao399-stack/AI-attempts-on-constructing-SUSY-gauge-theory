import OriginalActualWickSeparateComponent851
import OriginalActualCanonicalOpenWord851
import Mathlib.Tactic

/-! Exact graded swap of actual ordered source blocks when every
cross-component contraction is absent. This is the original Regions
§3 sign-one rearrangement of disjoint even factors, not an independent
probabilistic factorization. -/
namespace XuGap.ActualWickCrossComponentSwap851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 CliffordAlgebra
noncomputable section
variable {S V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => CliffordAlgebra Q0

def actualApplyLetter (u:S→V)(d:S→Module.Dual ℂ V)(i:S)(x:Ext):Ext:=
  ι Q0 (u i)*x+contractLeft (Q:=Q0) (d i) x

def actualApplyWord (u:S→V)(d:S→Module.Dual ℂ V):List S→Ext→Ext
  | [],x=>x
  | i::w,x=>actualApplyLetter u d i (actualApplyWord u d w x)

theorem actualApplyLetterSMul (u:S→V)(d:S→Module.Dual ℂ V)(i:S)(a:ℂ)(x:Ext):
    actualApplyLetter u d i (a • x)=a • actualApplyLetter u d i x:=by
  simp [actualApplyLetter,smul_add]

theorem actualApplyWordSMul (u:S→V)(d:S→Module.Dual ℂ V)(w:List S)(a:ℂ)(x:Ext):
    actualApplyWord u d w (a • x)=a • actualApplyWord u d w x:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>simp only [actualApplyWord,ih,actualApplyLetterSMul]

theorem actualCrossLetterSwap (u:S→V)(d:S→Module.Dual ℂ V)(i j:S)(x:Ext)
    (hij:d i (u j)=0)(hji:d j (u i)=0):
    actualApplyLetter u d i (actualApplyLetter u d j x)=
      -(actualApplyLetter u d j (actualApplyLetter u d i x)):=by
  have hι:ι Q0 (u i)*ι Q0 (u j)= -(ι Q0 (u j)*ι Q0 (u i)):=
    actualExteriorSwap u i j
  have hmul:ι Q0 (u i)*(ι Q0 (u j)*x)= -(ι Q0 (u j)*(ι Q0 (u i)*x)):=by
    rw [←mul_assoc, hι, neg_mul,mul_assoc]
  unfold actualApplyLetter
  simp only [mul_add,map_add,contractLeft_ι_mul,hij,hji,zero_smul,zero_sub]
  rw [hmul,contractLeft_comm (d:=d i) (d':=d j)]
  abel

theorem actualCrossLetterWordSwap (u:S→V)(d:S→Module.Dual ℂ V)(i:S)(w:List S)(x:Ext)
    (hCross:∀j∈w,d i (u j)=0 ∧ d j (u i)=0):
    actualApplyLetter u d i (actualApplyWord u d w x)=
      ((-1:ℂ)^w.length) • actualApplyWord u d w (actualApplyLetter u d i x):=by
  induction w with
  | nil=>simp [actualApplyWord]
  | cons j w ih=>
    obtain ⟨hij,hji⟩:=hCross j List.mem_cons_self
    simp only [actualApplyWord,List.length_cons]
    rw [actualCrossLetterSwap u d i j _ hij hji,ih (fun k hk=>hCross k (List.mem_cons_of_mem _ hk)),
      actualApplyLetterSMul,pow_succ]
    simp [neg_smul]

theorem actualCrossWordSwap (u:S→V)(d:S→Module.Dual ℂ V)(a b:List S)(x:Ext)
    (hCross:∀i∈a,∀j∈b,d i (u j)=0 ∧ d j (u i)=0):
    actualApplyWord u d a (actualApplyWord u d b x)=
      ((-1:ℂ)^(a.length*b.length)) • actualApplyWord u d b (actualApplyWord u d a x):=by
  induction a with
  | nil=>simp [actualApplyWord]
  | cons i a ih=>
    simp only [actualApplyWord,List.length_cons]
    rw [ih (fun k hk j hj=>hCross k (List.mem_cons_of_mem _ hk) j hj),actualApplyLetterSMul,
      actualCrossLetterWordSwap u d i b _ (hCross i List.mem_cons_self),smul_smul,Nat.succ_mul,pow_add]

theorem actualEvenComponentSwap (u:S→V)(d:S→Module.Dual ℂ V)(a b:List S)(x:Ext)
    (he:Even a.length)(hCross:∀i∈a,∀j∈b,d i (u j)=0 ∧ d j (u i)=0):
    actualApplyWord u d a (actualApplyWord u d b x)=actualApplyWord u d b (actualApplyWord u d a x):=by
  rw [actualCrossWordSwap u d a b x hCross]
  have hh:Even (a.length*b.length):=he.mul_right _
  obtain ⟨k,hk⟩:=hh
  rw [hk,←two_mul,pow_mul]
  norm_num

end
end XuGap.ActualWickCrossComponentSwap851
#print axioms XuGap.ActualWickCrossComponentSwap851.actualApplyLetterSMul
#print axioms XuGap.ActualWickCrossComponentSwap851.actualApplyWordSMul
#print axioms XuGap.ActualWickCrossComponentSwap851.actualCrossLetterSwap
#print axioms XuGap.ActualWickCrossComponentSwap851.actualCrossLetterWordSwap
#print axioms XuGap.ActualWickCrossComponentSwap851.actualCrossWordSwap
#print axioms XuGap.ActualWickCrossComponentSwap851.actualEvenComponentSwap
