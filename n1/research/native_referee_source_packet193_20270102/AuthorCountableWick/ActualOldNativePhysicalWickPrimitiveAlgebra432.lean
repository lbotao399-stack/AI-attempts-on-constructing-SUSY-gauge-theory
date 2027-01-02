import ActualOccupiedCountableColourPath432
import XuGap.ActualFiniteSU2OverlapU01
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}{Read:Type}
abbrev ActualOldNativeSpinSite432 (n:ℕ):=Site n×Fin 4
abbrev ActualOldNativeSpinFinePlus432 (n:ℕ):={i:ActualOldNativeSpinSite432 n // (i.2.val) < 2}
abbrev ActualOldNativeSpinCoarseMinus432 (m:ℕ):={i:ActualOldNativeSpinSite432 m // 2 ≤ (i.2.val)}
abbrev ActualOldNativeSpinCompression432(n m:ℕ):=ActualOldNativeSpinFinePlus432 n⊕ActualOldNativeSpinCoarseMinus432 m
namespace ActualCountableColorPath
variable {I J K:Type}
def col (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath I K Read):
    ActualCountableColorPath I (J⊕K) Read where
  Path i j:=Sum.elim (A.Path i) (B.Path i) j
  coeff i j:=match j with
    | .inl q=>A.coeff i q
    | .inr q=>B.coeff i q
  lift i j:=match j with
    | .inl q=>A.lift i q
    | .inr q=>B.lift i q
  reads i j:=match j with
    | .inl q=>A.reads i q
    | .inr q=>B.reads i q
  weight i j:=match j with
    | .inl q=>A.weight i q
    | .inr q=>B.weight i q
  weight_nonneg i j p:=by cases j with
    | inl q=>exact A.weight_nonneg i q p
    | inr q=>exact B.weight_nonneg i q p

def row (A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read):
    ActualCountableColorPath (I⊕J) K Read where
  Path i j:=Sum.elim (fun q=>A.Path q j) (fun q=>B.Path q j) i
  coeff i j:=match i with
    | .inl q=>A.coeff q j
    | .inr q=>B.coeff q j
  lift i j:=match i with
    | .inl q=>A.lift q j
    | .inr q=>B.lift q j
  reads i j:=match i with
    | .inl q=>A.reads q j
    | .inr q=>B.reads q j
  weight i j:=match i with
    | .inl q=>A.weight q j
    | .inr q=>B.weight q j
  weight_nonneg i j p:=by cases i with
    | inl q=>exact A.weight_nonneg q j p
    | inr q=>exact B.weight_nonneg q j p

end ActualCountableColorPath


namespace ActualCountableColorPath
variable {I J K:Type}
def left (A:ActualCountableColorPath (I⊕J) K Read):ActualCountableColorPath I K Read where
  Path i k:=A.Path (.inl i) k
  coeff i k:=A.coeff (.inl i) k
  lift i k:=A.lift (.inl i) k
  reads i k:=A.reads (.inl i) k
  weight i k:=A.weight (.inl i) k
  weight_nonneg i k:=A.weight_nonneg (.inl i) k

def right (A:ActualCountableColorPath (I⊕J) K Read):ActualCountableColorPath J K Read where
  Path j k:=A.Path (.inr j) k
  coeff j k:=A.coeff (.inr j) k
  lift j k:=A.lift (.inr j) k
  reads j k:=A.reads (.inr j) k
  weight j k:=A.weight (.inr j) k
  weight_nonneg j k:=A.weight_nonneg (.inr j) k
end ActualCountableColorPath


def actualOldNativeColorAF432 (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)(z:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinSite432 n) Read where
  Path i j:=match i with
    | .inl _=>Unit
    | .inr q=>(S.adj).Path q.val j
  coeff i j:=match i with
    | .inl p=>fun _=>if p.val=j then 1 else 0
    | .inr q=>fun path=>Complex.exp (z/2) • (S.adj).coeff q.val j path
  lift i j:=match i with
    | .inl _=>fun _=>0
    | .inr q=>(S.adj).lift q.val j
  reads i j:=match i with
    | .inl _=>fun _=>[]
    | .inr q=>(S.adj).reads q.val j
  weight i j:=match i with
    | .inl _=>fun _=>1
    | .inr q=>(S.adj).weight q.val j
  weight_nonneg i j p:=by cases i with
    | inl p=>norm_num
    | inr q=>exact (S.adj).weight_nonneg q.val j p

def actualOldNativeColorAG432 (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)(z:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinSite432 m) Read where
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

def actualOldNativeColorGram432 (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)(z:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  let RF:=(actualOldNativeColorAF432 S z).mul B
  let RFsharp:=((actualOldNativeColorAF432 S (star z)).mul B).adj
  let RG:=actualOldNativeColorAG432 S z
  let RGsharp:=(actualOldNativeColorAG432 S (star z)).adj
  let Hc:=ActualCountableColorPath.one.add (H.scale (-1))
  ((RF.mul P).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

/-- Same actual inverse source generates both rectangular rows. No
extra row shape or inverse for the hole bank. -/
def actualOldNativeColorKT432 (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
    (Zinv:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read)(z:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read:=
  let F:=(P.mul ((actualOldNativeColorAF432 S (star z)).mul B).adj).mul Zinv
  let G:=((ActualCountableColorPath.one.add (H.scale (-1))).mul
    (actualOldNativeColorAG432 S (star z)).adj).mul Zinv
  F.row G


def actualOldNativeColorSpinBlock432 (T:Matrix (Fin 4) (Fin 4) ℂ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read where
  Path _ _:=Unit
  coeff i j _:=if i.1=j.1 then T i.2 j.2 • (1:ActualColorBlock) else 0
  lift _ _ _:=0
  reads _ _ _:=[]
  weight _ _ _:=1
  weight_nonneg _ _ _:=by norm_num

def actualOldNativeColorPlusBlock432:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  actualOldNativeColorSpinBlock432 ((1/2:ℂ) • (1+gradingSpin))
def actualOldNativeColorMinusBlock432:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  actualOldNativeColorSpinBlock432 ((1/2:ℂ) • (1-gradingSpin))
def actualOldNativeColorJBlock432:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  actualOldNativeColorSpinBlock432 spinJ

structure ActualOldNativePhysicalWickPrimitiveBank432 (n m:ℕ)(Read:Type) where
  Pplus:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  J:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  Pminus:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  P:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  Pc:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  M0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  Mc:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read
  Ep:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 n) Read
  Eh:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read


def actualOldNativeBuildDistinctP1Wick432
    (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (B P0 P1:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
    (KT:ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read)
    (z:ℂ):ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  let M0:=(B.mul KT.left).mul (actualOldNativeColorAF432 S z)
  ⟨actualOldNativeColorPlusBlock432,actualOldNativeColorJBlock432,actualOldNativeColorMinusBlock432,P1,
      ActualCountableColorPath.one.add (P1.scale (-1)),M0,
      ActualCountableColorPath.one.add (M0.scale (-1)),
      KT.right.mul (actualOldNativeColorAF432 S z),
      ((B.mul KT.left).mul (actualOldNativeColorAG432 S z)).mul H⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBuildDistinctP1Wick432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorGram432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorKT432
