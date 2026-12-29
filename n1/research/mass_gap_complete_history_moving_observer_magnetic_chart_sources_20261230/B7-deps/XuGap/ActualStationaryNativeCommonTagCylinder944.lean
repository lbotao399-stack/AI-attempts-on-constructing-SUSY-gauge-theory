import XuGap.ActualStationaryLocalTagReindex944

/-! Actual native full raw tag laws on two physical periods. Each local
factor is derived from its own original whole likelihood by true query
restriction, then corresponding local site/bond tags are reindexed.
The only equality hypotheses are on the actual retained factors and
read, which must be supplied by genuine common physical lifted charts.
Different exterior roster sizes and tree tags are eliminated by their
own original conditional unit laws. No signed interacting law asserted. -/
noncomputable section
namespace XuGap.ActualStationaryNativeCommonTagCylinder944
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config)
open XuGap.ActualStationaryNativeLocalTagLaw944
open XuGap.ActualStationaryTagRestriction944
open XuGap.ActualStationaryBranchQueries948
open XuGap.ActualStationaryLocalTagReindex944

variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable (p:Site m→Prop) (r:Link m→Prop) [DecidablePred p] [DecidablePred r]

structure NativeTagCylinder where
  U : Config n
  s : Config n→Site m→A→ℝ
  b : Config n→(Site m→A)→Link m→B→ℝ
  t : Config n→(Site m→A)→(Link m→B)→T→ℝ
  a₀ : A
  Rq : {e:Link m//r e}→B→Finset (Site m)
  hRq : ∀ e j y,y∈Rq e j→p y
  hRead : ∀ e j,Reads (Rq e j) (fun i=>b U i e j)
  hs : ∀ y,∑ a,s U y a=1
  hb : ∀ i e,∑ j,b U i e j=1
  ht : ∀ i j,∑ k,t U i j k=1
  f : ({y:Site m//p y}→A)→({e:Link m//r e}→B)→ℂ

variable {p r}
def NativeTagCylinder.full (X:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r):ℂ:=
  ∑ R:OriginalWholeTag944 m A B T,
    X.f (fun y=>R.1 y) (fun e=>R.2.1 e)*(originalWholeWeight944 X.s X.b X.t X.U R:ℂ)

def NativeTagCylinder.localSite (X:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r)
    (y:{y:Site m//p y}) (a:A):ℂ:=X.s X.U y a

def NativeTagCylinder.localBond (X:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r)
    (i:{y:Site m//p y}→A) (e:{e:Link m//r e}) (j:B):ℂ:=
  restrictRead p X.a₀ (fun I=>X.b X.U I e j) i

theorem NativeTagCylinder.read_eq (X:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r):
    X.full=localTagValue X.localSite X.localBond X.f:=
  nativeWholeTag_local_query_marginal p r X.s X.b X.t X.U X.a₀
    X.Rq X.hRq X.hRead X.hs X.hb X.ht X.f

variable {n' m':ℕ} {T':Type} [Fintype T']
    {p':Site m'→Prop} {r':Link m'→Prop} [DecidablePred p'] [DecidablePred r']

theorem nativeCommonTagCylinder
    (X:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r)
    (Y:NativeTagCylinder (n:=n') (A:=A) (B:=B) (T:=T') p' r')
    (es:{y:Site m//p y}≃{z:Site m'//p' z})
    (eb:{e:Link m//r e}≃{d:Link m'//r' d})
    (hs:∀ y a,X.localSite y a=Y.localSite (es y) a)
    (hb:∀ i e j,X.localBond i e j=Y.localBond (fun z=>i (es.symm z)) (eb e) j)
    (hf:∀ i j,X.f i j=Y.f (fun z=>i (es.symm z)) (fun d=>j (eb.symm d))):
    X.full=Y.full:=by
  rw [X.read_eq,Y.read_eq]
  exact localTagValue_reindex es eb _ _ _ _ _ _ hs hb hf

end XuGap.ActualStationaryNativeCommonTagCylinder944
end
#print axioms XuGap.ActualStationaryNativeCommonTagCylinder944.NativeTagCylinder.read_eq
#print axioms XuGap.ActualStationaryNativeCommonTagCylinder944.nativeCommonTagCylinder

