import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Literal original rectangular (7), Regions §2, fixed-mark third
list Wick records. Every ordered open occurrence and contracted pair
is retained; signs arise by moving the first killing part through
the surviving ordered letters. This is the exact finite exterior
recursion BEFORE any positive absolute sum or Gaussian integration. -/
namespace XuGap.ActualWickOrderedRecords851
noncomputable section
open CliffordAlgebra
variable {S V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => CliffordAlgebra Q0

structure WickRecord (S:Type*) where
  opens:List S
  pairs:List (S×S)
  sign:ℂ

def firstContractRecords (i:S):List S→List (WickRecord S)
  | []=>[]
  | j::rest=>⟨rest,[(i,j)],1⟩::(firstContractRecords i rest).map (fun t=>⟨j::t.opens,t.pairs,-t.sign⟩)

def extendFirstRecord (i:S)(t:WickRecord S):List (WickRecord S):=
  ⟨i::t.opens,t.pairs,t.sign⟩::(firstContractRecords i t.opens).map (fun q=>
    ⟨q.opens,q.pairs++t.pairs,q.sign*t.sign⟩)

def actualWickRecords : List S→List (WickRecord S)
  | []=>[⟨[],[],1⟩]
  | i::rest=>(actualWickRecords rest).flatMap (extendFirstRecord i)

def openProduct (u:S→V):List S→Ext
  | []=>1
  | j::rest=>ι Q0 (u j)*openProduct u rest

def pairProduct (c:S→S→ℂ)(ps:List (S×S)):ℂ:=
  (ps.map (fun p=>c p.1 p.2)).prod

def evaluateRecord (u:S→V)(c:S→S→ℂ)(t:WickRecord S):Ext:=
  (t.sign*pairProduct c t.pairs) • openProduct u t.opens

def recordsValue (u:S→V)(c:S→S→ℂ)(ts:List (WickRecord S)):Ext:=
  (ts.map (evaluateRecord u c)).sum

def actualWickState (u:S→V)(d:S→Module.Dual ℂ V):List S→Ext
  | []=>1
  | i::rest=>ι Q0 (u i)*actualWickState u d rest+contractLeft (Q:=Q0) (d i) (actualWickState u d rest)

theorem actualPairProductAppend (c:S→S→ℂ)(p q:List (S×S)):
    pairProduct c (p++q)=pairProduct c p*pairProduct c q:=by
  simp [pairProduct,List.map_append,List.prod_append]

theorem actualFirstContractValue (u:S→V)(d:S→Module.Dual ℂ V)(c:S→S→ℂ)
    (hc:∀ i j,d i (u j)=c i j)(i:S)(w:List S):
    recordsValue u c (firstContractRecords i w)=contractLeft (Q:=Q0) (d i) (openProduct u w):=by
  induction w with
  | nil=>simp [firstContractRecords,recordsValue,openProduct]
  | cons j js ih=>
    simp only [firstContractRecords,recordsValue,List.map_cons,List.sum_cons,List.map_map]
    rw [openProduct,contractLeft_ι_mul,hc]
    change evaluateRecord u c ⟨js,[(i,j)],1⟩+
      ((firstContractRecords i js).map (fun t=>evaluateRecord u c ⟨j::t.opens,t.pairs,-t.sign⟩)).sum=
       c i j • openProduct u js-ι Q0 (u j)*contractLeft (Q:=Q0) (d i) (openProduct u js)
    have hhead:evaluateRecord u c ⟨js,[(i,j)],1⟩=c i j • openProduct u js:=by
      simp [evaluateRecord,pairProduct]
    rw [hhead,←ih]
    have htail: ∀ t:WickRecord S,evaluateRecord u c ⟨j::t.opens,t.pairs,-t.sign⟩=
      -(ι Q0 (u j)*evaluateRecord u c t):=by
      intro t
      simp only [evaluateRecord,openProduct,neg_mul,neg_smul,mul_smul_comm]
    simp_rw [htail]
    unfold recordsValue
    have hs : ∀ l:List (WickRecord S),
        (l.map (fun q=> -(ι Q0 (u j)*evaluateRecord u c q))).sum=
          -(ι Q0 (u j)*(l.map (evaluateRecord u c)).sum):=by
      intro l
      induction l with
      | nil=>simp
      | cons q l ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add,neg_add]
    rw [hs]
    abel

theorem actualExtendFirstValue (u:S→V)(d:S→Module.Dual ℂ V)(c:S→S→ℂ)
    (hc:∀ i j,d i (u j)=c i j)(i:S)(t:WickRecord S):
    recordsValue u c (extendFirstRecord i t)=ι Q0 (u i)*evaluateRecord u c t+
      contractLeft (Q:=Q0) (d i) (evaluateRecord u c t):=by
  simp only [extendFirstRecord,recordsValue,List.map_cons,List.sum_cons,List.map_map]
  have hhead:evaluateRecord u c ⟨i::t.opens,t.pairs,t.sign⟩=
      ι Q0 (u i)*evaluateRecord u c t:=by
    simp [evaluateRecord,openProduct]
  rw [hhead]
  have htail:∀ q:WickRecord S,
    evaluateRecord u c ⟨q.opens,q.pairs++t.pairs,q.sign*t.sign⟩=
      (t.sign*pairProduct c t.pairs) • evaluateRecord u c q:=by
    intro q
    rw [evaluateRecord,actualPairProductAppend,evaluateRecord,smul_smul]
    congr 1
    ring
  change _+((firstContractRecords i t.opens).map (fun q=>evaluateRecord u c
    ⟨q.opens,q.pairs++t.pairs,q.sign*t.sign⟩)).sum=_
  simp_rw [htail]
  have hs : ∀ l:List (WickRecord S),
      (l.map (fun q=>(t.sign*pairProduct c t.pairs) • evaluateRecord u c q)).sum=
        (t.sign*pairProduct c t.pairs) • (l.map (evaluateRecord u c)).sum:=by
    intro l
    induction l with
    | nil=>simp
    | cons q l ih=>simp only [List.map_cons,List.sum_cons,ih,smul_add]
  rw [hs]
  change _+ (t.sign*pairProduct c t.pairs) • recordsValue u c (firstContractRecords i t.opens)=_
  rw [actualFirstContractValue u d c hc]
  simp only [evaluateRecord,map_smul]

theorem actualWickRecordsExact (u:S→V)(d:S→Module.Dual ℂ V)(c:S→S→ℂ)
    (hc:∀ i j,d i (u j)=c i j)(w:List S):
    recordsValue u c (actualWickRecords w)=actualWickState u d w:=by
  induction w with
  | nil=>simp [actualWickRecords,recordsValue,evaluateRecord,pairProduct,openProduct,actualWickState]
  | cons i w ih=>
    have hsum:∀ ts:List (WickRecord S),recordsValue u c (ts.flatMap (extendFirstRecord i))=
      ι Q0 (u i)*recordsValue u c ts+contractLeft (Q:=Q0) (d i) (recordsValue u c ts):=by
      intro ts
      induction ts with
      | nil=>simp [recordsValue]
      | cons t ts hts=>
        simp only [List.flatMap_cons,recordsValue,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        change recordsValue u c (extendFirstRecord i t)+recordsValue u c (ts.flatMap (extendFirstRecord i))=_
        rw [actualExtendFirstValue u d c hc,hts]
        simp only [recordsValue,mul_add,map_add]
        abel
    rw [actualWickRecords,hsum,ih,actualWickState]

/-- Every record sign has norm one; no factorial inserted by matching. -/
theorem actualFirstContractSign (i:S)(w:List S):∀ t∈firstContractRecords i w,‖t.sign‖=1:=by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons j js ih=>
    intro t ht
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · simp
    · simpa using ih q hq

theorem actualWickSign (w:List S):∀ t∈actualWickRecords w,‖t.sign‖=1:=by
  induction w with
  | nil=>intro t ht; simp [actualWickRecords] at ht; subst t; simp
  | cons i w ih=>
    intro t ht
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨p,hp,rfl⟩
    · exact ih q hq
    · simp [actualFirstContractSign i q.opens p hp,ih q hq]


/-- On the formal signed occurrence space, every literal ordered
contraction matrix has a canonical dual realization. One need not
invert the physical open end map to define it. -/
def signedBasis (S:Type*)[DecidableEq S](i:S):S→₀ℂ:=Finsupp.single i 1

def signedContraction (S:Type*)(c:S→S→ℂ)(i:S):Module.Dual ℂ (S→₀ℂ):=
  Finsupp.linearCombination ℂ (c i)

theorem actualSignedContractionRead [DecidableEq S](c:S→S→ℂ)(i j:S):
    signedContraction S c i (signedBasis S j)=c i j:=by
  simp [signedContraction,signedBasis,Finsupp.linearCombination_single]

theorem actualThreeListWickRecords [DecidableEq S](c:S→S→ℂ)(w:List S):
    recordsValue (signedBasis S) c (actualWickRecords w)=
      actualWickState (signedBasis S) (signedContraction S c) w:=
  actualWickRecordsExact _ _ c (actualSignedContractionRead c) w


variable {W:Type*}[AddCommGroup W][Module ℂ W]
/-- The real occupied open kernel maps each formal surviving signed
occurrence to its actual particle/hole output vector. The exterior
homomorphism exists without injectivity/surjectivity of that map. -/
def actualOpenTransfer (opn:S→W):
    CliffordAlgebra (0:QuadraticForm ℂ (S→₀ℂ))→ₐ[ℂ]CliffordAlgebra (0:QuadraticForm ℂ W):=
  CliffordAlgebra.lift _ ⟨(ι (0:QuadraticForm ℂ W)).comp (Finsupp.linearCombination ℂ opn),fun x=>by
    simp [LinearMap.comp_apply,ι_sq_scalar]⟩

theorem actualOpenTransferBasis [DecidableEq S](opn:S→W)(i:S):
    actualOpenTransfer opn (ι (0:QuadraticForm ℂ (S→₀ℂ)) (signedBasis S i))=
      ι (0:QuadraticForm ℂ W) (opn i):=by
  simp [actualOpenTransfer,signedBasis,Finsupp.linearCombination_single]

theorem actualOpenTransferWord [DecidableEq S](opn:S→W)(w:List S):
    actualOpenTransfer opn (openProduct (signedBasis S) w)=openProduct opn w:=by
  induction w with
  | nil=>simp [openProduct]
  | cons i w ih=>simp [openProduct,actualOpenTransferBasis,ih]

theorem actualOccupiedOrderedWickOpen [DecidableEq S](c:S→S→ℂ)(opn:S→W)(w:List S):
    actualOpenTransfer opn (actualWickState (signedBasis S) (signedContraction S c) w)=
      recordsValue opn c (actualWickRecords w):=by
  rw [←actualThreeListWickRecords c]
  unfold recordsValue
  rw [map_list_sum]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  simp [Function.comp_apply,evaluateRecord,actualOpenTransferWord]

end
end XuGap.ActualWickOrderedRecords851
#print axioms XuGap.ActualWickOrderedRecords851.actualPairProductAppend
#print axioms XuGap.ActualWickOrderedRecords851.actualFirstContractValue
#print axioms XuGap.ActualWickOrderedRecords851.actualExtendFirstValue
#print axioms XuGap.ActualWickOrderedRecords851.actualWickRecordsExact
#print axioms XuGap.ActualWickOrderedRecords851.actualFirstContractSign
#print axioms XuGap.ActualWickOrderedRecords851.actualWickSign
#print axioms XuGap.ActualWickOrderedRecords851.actualSignedContractionRead
#print axioms XuGap.ActualWickOrderedRecords851.actualThreeListWickRecords
#print axioms XuGap.ActualWickOrderedRecords851.actualOpenTransferBasis
#print axioms XuGap.ActualWickOrderedRecords851.actualOpenTransferWord
#print axioms XuGap.ActualWickOrderedRecords851.actualOccupiedOrderedWickOpen
