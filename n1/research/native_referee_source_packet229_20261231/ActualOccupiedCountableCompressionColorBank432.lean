import ActualOccupiedFirstBareColourBank432

/-! Full actual countable physical compression expression, built
from genuine color-block smooth column and corrected band path banks.
Every path multiplication keeps actual lifted displacement, support
and intermediate spin/site. This is the actual pre-absolute Gram
source; physical grouped free subtraction follows on this full bank.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix

variable {N M:ℕ+}{Read:Type}
abbrev SpinFinePlus (N:ℕ+):={i:SpinSite N // i.2.val<2}
abbrev SpinCoarseMinus (M:ℕ+):={i:SpinSite M // 2≤i.2.val}
abbrev SpinCompression (N M:ℕ+):=SpinFinePlus N⊕SpinCoarseMinus M

/-- Literal column S†, full 3×3 color transport. The read map is
identity for ordinary MID and actual two stored links in the
hard-two first step; path coefficient uses the genuine MID link
product in the latter (hence exact doubled actual route). -/
def actualSmoothColorColumnBank (L:ℕ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=ActualSmoothPathChoice L
  coeff x y p:=
    let route:=actualSmoothPathRoute L p
    if actualOccupiedPaperRouteEnd x.1 route=actualSmoothRoot L y.1 ∧ x.2=y.2 then
      (actualSmoothColumnScalar L*actualOccupiedPaperAP cut x.1 route) •
        Paper.adjoint (actualOccupiedPaperTransport Vf x.1 route)
    else 0
  lift _ _ p:=fun i=>(stride:ℤ)*actualSmoothTotalOffset L p.1 i
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualSmoothPathRoute L p)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualSmoothPathRoute L p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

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

def actualColorAF (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)(z:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinSite N) Read where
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

def actualColorAG (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)(z:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinSite M) Read where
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

def actualColorStationaryC (G P:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  ((ActualCountableColorPath.one.add (P.scale (-1))).mul G).mul P

def actualColorGram (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
    (P B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  let RF:=(actualColorAF S z).mul B
  let RFsharp:=((actualColorAF S (star z)).mul B).adj
  let RG:=actualColorAG S z
  let RGsharp:=(actualColorAG S (star z)).adj
  let Hc:=ActualCountableColorPath.one.add (H.scale (-1))
  ((RF.mul P).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

/-- Same actual inverse source generates both rectangular rows. No
extra row shape or inverse for the hole bank. -/
def actualColorKT (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
    (P B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (Zinv:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read)(z:ℂ):
    ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read:=
  let F:=(P.mul ((actualColorAF S (star z)).mul B).adj).mul Zinv
  let G:=((ActualCountableColorPath.one.add (H.scale (-1))).mul
    (actualColorAG S (star z)).adj).mul Zinv
  F.row G

end Step17Source.Occupied.Marked
