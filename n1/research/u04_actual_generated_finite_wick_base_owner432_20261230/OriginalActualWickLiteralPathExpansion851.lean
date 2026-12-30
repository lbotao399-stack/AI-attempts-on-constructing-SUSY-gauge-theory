import OriginalActualWickOrderedRecords851
import Mathlib.Tactic

/-! Exact finite path expansion of the actual ordered Wick polynomial.
The path lists remain ordered occurrence lists: repeated numerical
coefficients never merge before expansion. Each contracted pair uses its
actual full kernel occurrence once, each unpaired letter its actual
open kernel occurrence once. This is equality in the exterior algebra,
prior to the positive row-price estimate. -/
namespace XuGap.ActualWickLiteralPathExpansion851
open ActualWickOrderedRecords851 CliffordAlgebra
noncomputable section
variable {S OP CP Out V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => CliffordAlgebra Q0

def actualOpenPaths (O:S→List OP):List S→List (List (S×OP))
  | []=>[[]]
  | i::w=>(O i).flatMap (fun p=>(actualOpenPaths O w).map (fun q=>(i,p)::q))

def actualPairPaths (P:S→S→List CP):List (S×S)→List (List ((S×S)×CP))
  | []=>[[]]
  | i::w=>(P i.1 i.2).flatMap (fun p=>(actualPairPaths P w).map (fun q=>(i,p)::q))

def actualOpenPathWord (target:S→OP→Out)(w:List (S×OP)):List Out:=
  w.map (fun s=>target s.1 s.2)

def actualOpenPathCoef (a:S→OP→ℂ)(w:List (S×OP)):ℂ:=
  (w.map (fun s=>a s.1 s.2)).prod

def actualPairPathCoef (a:S→S→CP→ℂ)(w:List ((S×S)×CP)):ℂ:=
  (w.map (fun s=>a s.1.1 s.1.2 s.2)).prod

def actualOpenKernel (O:S→List OP)(a:S→OP→ℂ)(target:S→OP→Out)(b:Out→V)(i:S):V:=
  ((O i).map (fun p=>a i p • b (target i p))).sum

def actualPairKernel (P:S→S→List CP)(a:S→S→CP→ℂ)(i j:S):ℂ:=
  ((P i j).map (a i j)).sum

def openPathEval (a:S→OP→ℂ)(target:S→OP→Out)(b:Out→V)(w:List (S×OP)):Ext:=
  actualOpenPathCoef a w • openProduct b (actualOpenPathWord target w)

theorem actualOpenPathEvalCons (a:S→OP→ℂ)(target:S→OP→Out)(b:Out→V)(i:S)(p:OP)(w:List (S×OP)):
    openPathEval a target b ((i,p)::w)=
      (a i p • CliffordAlgebra.ι Q0 (b (target i p)))*openPathEval a target b w:=by
  simp only [openPathEval,actualOpenPathCoef,actualOpenPathWord,List.map_cons,List.prod_cons,openProduct,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (a i p)]

theorem actualOpenPathSumExact (O:S→List OP)(a:S→OP→ℂ)(target:S→OP→Out)(b:Out→V)(w:List S):
    ((actualOpenPaths O w).map (openPathEval a target b)).sum=
      openProduct (actualOpenKernel O a target b) w:=by
  induction w with
  | nil=>simp [actualOpenPaths,openPathEval,actualOpenPathCoef,actualOpenPathWord,openProduct]
  | cons i w ih=>
    have hm:∀ l:List (List (S×OP)),∀ p:OP,
      (l.map (fun q=>openPathEval a target b ((i,p)::q))).sum=
        (a i p • CliffordAlgebra.ι Q0 (b (target i p)))*(l.map (openPathEval a target b)).sum:=by
      intro l p
      induction l with
      | nil=>simp
      | cons q l ihl=>
        simp only [List.map_cons,List.sum_cons]
        rw [actualOpenPathEvalCons,ihl,mul_add]
    have hp:∀ l:List OP,
      ((l.flatMap (fun p=>(actualOpenPaths O w).map (fun q=>(i,p)::q))).map
        (openPathEval a target b)).sum=
        CliffordAlgebra.ι Q0 ((l.map (fun p=>a i p • b (target i p))).sum)*
          ((actualOpenPaths O w).map (openPathEval a target b)).sum:=by
      intro l
      induction l with
      | nil=>simp
      | cons p l ihl=>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons]
        change ((actualOpenPaths O w).map (fun q=>openPathEval a target b ((i,p)::q))).sum+_ = _
        rw [hm,ihl,map_add,map_smul,add_mul]
    change _=CliffordAlgebra.ι Q0 (actualOpenKernel O a target b i)*
      openProduct (actualOpenKernel O a target b) w
    rw [actualOpenPaths,hp,ih]
    rfl

theorem actualPairPathSumExact (P:S→S→List CP)(a:S→S→CP→ℂ)(w:List (S×S)):
    ((actualPairPaths P w).map (actualPairPathCoef a)).sum=pairProduct (actualPairKernel P a) w:=by
  induction w with
  | nil=>simp [actualPairPaths,actualPairPathCoef,pairProduct]
  | cons i w ih=>
    have hm:∀ l:List (List ((S×S)×CP)),∀ p:CP,
      (l.map (fun q=>actualPairPathCoef a ((i,p)::q))).sum=
        a i.1 i.2 p*(l.map (actualPairPathCoef a)).sum:=by
      intro l p
      induction l with
      | nil=>simp
      | cons q l ihl=>
        simp only [List.map_cons,List.sum_cons]
        have hq:actualPairPathCoef a ((i,p)::q)=a i.1 i.2 p*actualPairPathCoef a q:=rfl
        rw [hq,ihl,mul_add]
    have hp:∀ l:List CP,
      ((l.flatMap (fun p=>(actualPairPaths P w).map (fun q=>(i,p)::q))).map (actualPairPathCoef a)).sum=
        (l.map (a i.1 i.2)).sum*((actualPairPaths P w).map (actualPairPathCoef a)).sum:=by
      intro l
      induction l with
      | nil=>simp
      | cons p l ihl=>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons]
        change ((actualPairPaths P w).map (fun q=>actualPairPathCoef a ((i,p)::q))).sum+_ = _
        rw [hm,ihl,add_mul]
    rw [actualPairPaths,hp,ih]
    rfl

theorem actualWickRecordPathExpansion (O:S→List OP)(P:S→S→List CP)
    (a:S→OP→ℂ)(c:S→S→CP→ℂ)(target:S→OP→Out)(b:Out→V)(t:WickRecord S):
    evaluateRecord (actualOpenKernel O a target b) (actualPairKernel P c) t=
      (t.sign*((actualPairPaths P t.pairs).map (actualPairPathCoef c)).sum) •
        ((actualOpenPaths O t.opens).map (openPathEval a target b)).sum:=by
  rw [actualPairPathSumExact,actualOpenPathSumExact]
  rfl

end
end XuGap.ActualWickLiteralPathExpansion851
#print axioms XuGap.ActualWickLiteralPathExpansion851.actualOpenPathEvalCons
#print axioms XuGap.ActualWickLiteralPathExpansion851.actualOpenPathSumExact
#print axioms XuGap.ActualWickLiteralPathExpansion851.actualPairPathSumExact
#print axioms XuGap.ActualWickLiteralPathExpansion851.actualWickRecordPathExpansion
