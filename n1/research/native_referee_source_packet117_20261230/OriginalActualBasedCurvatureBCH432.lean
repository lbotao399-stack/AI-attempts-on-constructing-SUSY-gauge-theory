import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic

/-! Exact degree two logarithm of the actual based SU2 fundamental
curvature factors, in the literal Mat2 matrix algebra. Every factor
has its full nonlinear first/second transported curvature jet before
multiplication; no commuting matrix coefficients. -/
namespace OriginalActualBasedCurvatureBCH432
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section

structure CurvJet where
  linear:Mat2
  quadratic:Mat2

def expJet (a:CurvJet):CurvJet:=
  ⟨a.linear,a.quadratic+(1/2:ℂ) • (a.linear*a.linear)⟩

def logJet (a:CurvJet):CurvJet:=
  ⟨a.linear,a.quadratic-(1/2:ℂ) • (a.linear*a.linear)⟩

def mulJet (a b:CurvJet):CurvJet:=
  ⟨a.linear+b.linear,a.quadratic+b.quadratic+a.linear*b.linear⟩

def bchJet (a b:CurvJet):CurvJet:=
  ⟨a.linear+b.linear,a.quadratic+b.quadratic+
    (1/2:ℂ) • (a.linear*b.linear-b.linear*a.linear)⟩

def zeroJet:CurvJet:=⟨0,0⟩

theorem actualLogExpJet (a:CurvJet):logJet (expJet a)=a:=by
  cases a
  simp [logJet,expJet]

theorem actualExpMulJet (a b:CurvJet):
    mulJet (expJet a) (expJet b)=expJet (bchJet a b):=by
  cases a with
  | mk al aq=>
    cases b with
    | mk bl bq=>
      unfold mulJet expJet bchJet
      congr 1
      ext i j
      simp [Matrix.mul_apply,Fin.sum_univ_two]
      ring

theorem actualPairLogJet (a b:CurvJet):
    logJet (mulJet (expJet a) (expJet b))=bchJet a b:=by
  rw [actualExpMulJet,actualLogExpJet]

/-- Literal ordered sum of the commutators: the outer factor a
is earlier than each subsequent b, with its true noncommuting sign. -/
def orderedComm : List CurvJet→Mat2
  | []=>0
  | a::v=>(v.map (fun b=>a.linear*b.linear-b.linear*a.linear)).sum+orderedComm v

def totalCurv (v:List CurvJet):CurvJet:=
  ⟨(v.map CurvJet.linear).sum,
    (v.map CurvJet.quadratic).sum+(1/2:ℂ) • orderedComm v⟩

def actualProductJets : List CurvJet→CurvJet
  | []=>zeroJet
  | a::v=>mulJet (expJet a) (actualProductJets v)

theorem actualOrderedComm_head (a:CurvJet)(v:List CurvJet):
    (v.map (fun b=>a.linear*b.linear-b.linear*a.linear)).sum=
      a.linear*(v.map CurvJet.linear).sum-(v.map CurvJet.linear).sum*a.linear:=by
  induction v with
  | nil=>simp
  | cons b v ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add,add_mul];abel

theorem actualTotalCurv_cons (a:CurvJet)(v:List CurvJet):
    totalCurv (a::v)=bchJet a (totalCurv v):=by
  unfold totalCurv bchJet
  simp only [List.map_cons,List.sum_cons,orderedComm,actualOrderedComm_head,smul_add]
  congr 1
  abel

theorem actualOrderedExpJet (v:List CurvJet):
    actualProductJets v=expJet (totalCurv v):=by
  induction v with
  | nil=>simp [actualProductJets,zeroJet,totalCurv,orderedComm,expJet]
  | cons a v ih=>
    rw [actualProductJets,ih,actualExpMulJet,actualTotalCurv_cons]

theorem actualOrderedBasedLog (v:List CurvJet):
    logJet (actualProductJets v)=totalCurv v:=by
  rw [actualOrderedExpJet,actualLogExpJet]

/-- Physical original based factors C_l=Ad(Q_l) log P_l already
have their own true transported first/second derivatives. The
conjugated matrix argument is actual SU2 fundamental, not a
commutative scalar replacement. -/
def transportedJet (g:SU2)(a:CurvJet):CurvJet:=
  ⟨fundamental g*a.linear*star (fundamental g),
    fundamental g*a.quadratic*star (fundamental g)⟩

theorem actualTransportedBasedLog (v:List (SU2×CurvJet)):
    logJet (actualProductJets (v.map fun p=>transportedJet p.1 p.2))=
      totalCurv (v.map fun p=>transportedJet p.1 p.2):=
  actualOrderedBasedLog _

/-- Physical moving-frame jet. The zeroth curvature coefficient is zero; the
quadratic frame coefficient therefore never enters this degree-two read. -/
structure FullJet2 where
  constant:Mat2
  linear:Mat2
  quadratic:Mat2

def fullMul (a b:FullJet2):FullJet2:=
  ⟨a.constant*b.constant,
    a.constant*b.linear+a.linear*b.constant,
    a.constant*b.quadratic+a.linear*b.linear+a.quadratic*b.constant⟩

def fullStar (a:FullJet2):FullJet2:=
  ⟨star a.constant,star a.linear,star a.quadratic⟩

def movingTransportedJet (g:FullJet2)(a:CurvJet):CurvJet:=
  ⟨g.constant*a.linear*star g.constant,
    g.constant*a.quadratic*star g.constant+
      g.linear*a.linear*star g.constant+
      g.constant*a.linear*star g.linear⟩

theorem actualMovingTransport (g:FullJet2)(a:CurvJet):
    fullMul (fullMul g ⟨0,a.linear,a.quadratic⟩) (fullStar g)=
      ⟨0,(movingTransportedJet g a).linear,(movingTransportedJet g a).quadratic⟩:=by
  simp [fullMul,fullStar,movingTransportedJet,add_mul]
  abel

theorem actualMovingBasedLog (v:List (FullJet2×CurvJet)):
    logJet (actualProductJets (v.map fun p=>movingTransportedJet p.1 p.2))=
      totalCurv (v.map fun p=>movingTransportedJet p.1 p.2):=
  actualOrderedBasedLog _

end
end OriginalActualBasedCurvatureBCH432
#print axioms OriginalActualBasedCurvatureBCH432.actualLogExpJet
#print axioms OriginalActualBasedCurvatureBCH432.actualExpMulJet
#print axioms OriginalActualBasedCurvatureBCH432.actualPairLogJet
#print axioms OriginalActualBasedCurvatureBCH432.actualOrderedComm_head
#print axioms OriginalActualBasedCurvatureBCH432.actualTotalCurv_cons
#print axioms OriginalActualBasedCurvatureBCH432.actualOrderedExpJet
#print axioms OriginalActualBasedCurvatureBCH432.actualOrderedBasedLog
#print axioms OriginalActualBasedCurvatureBCH432.actualTransportedBasedLog

#print axioms OriginalActualBasedCurvatureBCH432.actualMovingTransport
#print axioms OriginalActualBasedCurvatureBCH432.actualMovingBasedLog
