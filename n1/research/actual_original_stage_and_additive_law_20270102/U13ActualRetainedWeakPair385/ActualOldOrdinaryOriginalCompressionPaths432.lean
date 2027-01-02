import ActualOldOrdinaryOriginalVariableColumnBank432
/-! Literal original countable AF/AG/Gram/KT path topology
from ActualOccupiedCountableCompressionColorBank432 at historical
12304d6b. Native old spin/site types; same full color blocks,
identity Unit branches, S or S.adj path branches, actual factors
exp(z/2), reflected sharp z, actual products. No independent
rectangular row or inverse fitting. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
variable {N M:ℕ}{Read:Type}
abbrev ActualOldOrdinaryOriginalFinePlus432(N:ℕ):=
  {i:ActualOldOrdinaryOriginalNativeSpin432 N // i.2.val < 2}
abbrev ActualOldOrdinaryOriginalCoarseMinus432(M:ℕ):=
  {i:ActualOldOrdinaryOriginalNativeSpin432 M // 2 ≤ i.2.val}
abbrev ActualOldOrdinaryOriginalCompression432(N M:ℕ):=
  ActualOldOrdinaryOriginalFinePlus432 N⊕ActualOldOrdinaryOriginalCoarseMinus432 M

def actualOldOrdinaryOriginalColorAF432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ):ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M)
      (ActualOldOrdinaryOriginalNativeSpin432 N) Read where
  Path i j:=match i with
    | .inl _=>Unit
    | .inr q=>S.adj.Path q.val j
  coeff i j:=match i with
    | .inl p=>fun _=>if p.val=j then 1 else 0
    | .inr q=>fun path=>Complex.exp (z/2) • S.adj.coeff q.val j path
  lift i j:=match i with
    | .inl _=>fun _=>0
    | .inr q=>S.adj.lift q.val j
  reads i j:=match i with
    | .inl _=>fun _=>[]
    | .inr q=>S.adj.reads q.val j
  weight i j:=match i with
    | .inl _=>fun _=>1
    | .inr q=>S.adj.weight q.val j
  weight_nonneg i j p:=by cases i with
    | inl p=>norm_num
    | inr q=>exact S.adj.weight_nonneg q.val j p

def actualOldOrdinaryOriginalColorAG432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ):ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M)
      (ActualOldOrdinaryOriginalNativeSpin432 M) Read where
  Path i j:=match i with
    | .inl p=>S.Path p.val j
    | .inr _=>Unit
  coeff i j:=match i with
    | .inl p=>fun path=>Complex.exp (z/2) • S.coeff p.val j path
    | .inr q=>fun _=>if q.val=j then 1 else 0
  lift i j:=match i with
    | .inl p=>S.lift p.val j
    | .inr _=>fun _=>0
  reads i j:=match i with
    | .inl p=>S.reads p.val j
    | .inr _=>fun _=>[]
  weight i j:=match i with
    | .inl p=>S.weight p.val j
    | .inr _=>fun _=>1
  weight_nonneg i j p:=by cases i with
    | inl q=>exact S.weight_nonneg q.val j p
    | inr _=>norm_num

def actualOldOrdinaryOriginalPathRow432{I J K:Type}
    (A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read):
    ActualCountableColorPath (I⊕J) K Read where
  Path i j:=Sum.elim (fun q=>A.Path q j) (fun q=>B.Path q j) i
  coeff i j:=match i with | .inl q=>A.coeff q j | .inr q=>B.coeff q j
  lift i j:=match i with | .inl q=>A.lift q j | .inr q=>B.lift q j
  reads i j:=match i with | .inl q=>A.reads q j | .inr q=>B.reads q j
  weight i j:=match i with | .inl q=>A.weight q j | .inr q=>B.weight q j
  weight_nonneg i j p:=by cases i with
    | inl q=>exact A.weight_nonneg q j p
    | inr q=>exact B.weight_nonneg q j p

def actualOldOrdinaryOriginalColorGram432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (P B:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read)
    (H:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 M) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ):ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M)
      (ActualOldOrdinaryOriginalCompression432 N M) Read:=
  let RF:=(actualOldOrdinaryOriginalColorAF432 S z).mul B
  let RFsharp:=((actualOldOrdinaryOriginalColorAF432 S (star z)).mul B).adj
  let RG:=actualOldOrdinaryOriginalColorAG432 S z
  let RGsharp:=(actualOldOrdinaryOriginalColorAG432 S (star z)).adj
  let Hc:=ActualCountableColorPath.one.add (H.scale (-1))
  ((RF.mul P).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

def actualOldOrdinaryOriginalColorKT432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (P B:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read)
    (H:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 M) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (Zinv:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M)
       (ActualOldOrdinaryOriginalCompression432 N M) Read)(z:ℂ):
    ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N⊕ActualOldOrdinaryOriginalNativeSpin432 M)
      (ActualOldOrdinaryOriginalCompression432 N M) Read:=
  let F:=(P.mul ((actualOldOrdinaryOriginalColorAF432 S (star z)).mul B).adj).mul Zinv
  let G:=((ActualCountableColorPath.one.add (H.scale (-1))).mul
    (actualOldOrdinaryOriginalColorAG432 S (star z)).adj).mul Zinv
  actualOldOrdinaryOriginalPathRow432 F G

theorem actualOldOrdinaryOriginalColorAFFlat432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (hS:actualOldOrdinaryOriginalFlatPathScalar432 S)(z:ℂ):
    actualOldOrdinaryOriginalFlatPathScalar432 (actualOldOrdinaryOriginalColorAF432 S z):=by
  intro i j p
  cases i with
  | inl i=>by_cases h:i.val=j
           · exact ⟨1,by simp [actualOldOrdinaryOriginalColorAF432,h]⟩
           · exact ⟨0,by simp [actualOldOrdinaryOriginalColorAF432,h]⟩
  | inr i=>
    obtain ⟨a,ha⟩:=actualOldOrdinaryOriginalFlatPathAdj432 S hS i.val j p
    exact ⟨Complex.exp (z/2)*a,by change Complex.exp (z/2)•S.adj.coeff i.val j p=_;rw [ha,smul_smul]⟩

theorem actualOldOrdinaryOriginalColorAGFlat432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (hS:actualOldOrdinaryOriginalFlatPathScalar432 S)(z:ℂ):
    actualOldOrdinaryOriginalFlatPathScalar432 (actualOldOrdinaryOriginalColorAG432 S z):=by
  intro i j p
  cases i with
  | inl i=>
    obtain ⟨a,ha⟩:=hS i.val j p
    exact ⟨Complex.exp (z/2)*a,by change Complex.exp (z/2)•S.coeff i.val j p=_;rw [ha,smul_smul]⟩
  | inr i=>by_cases h:i.val=j
           · exact ⟨1,by simp [actualOldOrdinaryOriginalColorAG432,h]⟩
           · exact ⟨0,by simp [actualOldOrdinaryOriginalColorAG432,h]⟩

theorem actualOldOrdinaryOriginalPathRowFlat432{I J K:Type}
    (A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A)(hB:actualOldOrdinaryOriginalFlatPathScalar432 B):
    actualOldOrdinaryOriginalFlatPathScalar432 (actualOldOrdinaryOriginalPathRow432 A B):=by
  intro i j p
  cases i with
  | inl i=>exact hA i j p
  | inr i=>exact hB i j p
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAFFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAGFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPathRowFlat432
