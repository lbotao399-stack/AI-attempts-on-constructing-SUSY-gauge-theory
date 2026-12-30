import OriginalActualNativeStationaryActionGauge851
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeStationaryActionSum851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativePredictorGaugeCovariance851
  ActualNativeStationaryActionGauge851 ActualNativeOrderedPathAnalyticJet851
  ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ} [NeZero n]

/-- The actual four native ordered plaquette steps are closed. -/
theorem plaqueSteps_closed (x:Site n) (j i:Fin 4) :
    endSigned x (plaqueSteps j i)=x := by
  simp only [plaqueSteps,endSigned,stepEnd]
  rw [advance_comm x j i,retreat_advance,retreat_advance]

/-- Actual Wilson direct group action on the true four physical
ordered native links. -/
def directWilson (U:Config n) (x:Site n) (j i:Fin 4):ℝ :=
  groupCost (signedTransport U x (plaqueSteps j i))

theorem directWilsonGauge (U:Config n) (g:Site n→SU2) (x:Site n) (j i:Fin 4) :
    directWilson (gauge U g) x j i=directWilson U x j i := by
  unfold directWilson
  rw [transportGauge,plaqueSteps_closed,costConjugate]

/-- A literal actual transported curvature contraction row has its
arity, native anchor, source paths and ordered curvature paths.
Used for both the ell-row quadratic and original C3,C4 curvature
terms; the actual tensor/row norm contraction is invariant under
the same anchor conjugation. -/
structure CurvRow where
  arity:ℕ
  anchor:Site n
  p:Fin arity→List Step
  q:Fin arity→List Step
  closed:∀ i,endSigned (endSigned anchor (p i)) (q i)=endSigned anchor (p i)
  eval:(Fin arity→Mat2)→ℝ
  invariant:∀ r z,eval (fun i=>conjugate r (z i))=eval z

def curvRowValue (R:CurvRow (n:=n)) (U:Config n) : ℝ :=
  R.eval (fun i=>skew (transportedLoop U R.anchor (R.p i) (R.q i)))

theorem curvRowValueGauge (R:CurvRow (n:=n)) (U:Config n) (g:Site n→SU2) :
    curvRowValue R (gauge U g)=curvRowValue R U :=
  curvatureTermGauge U g R.anchor R.p R.q R.closed R.eval R.invariant

/-- Literal finite (7.1) stationary action with actual fine winding
torus period, actual original weights/scalar rows, and actual
prescribed coarse bond and predicted group mean. -/
def blockAction {P R B:Type} [Fintype P] [Fintype R] [Fintype B]
    (x:P→Site n) (d e:P→Fin 4) (rows:R→CurvRow (n:=n))
    (cd κ:ℝ) (U:Config n) (V Q:B→SU2) : ℝ :=
  cd*(∑ p,directWilson U (x p) (d p) (e p))+
    (∑ r,curvRowValue (rows r) U)+κ*(∑ b,groupCost (V b*(Q b)⁻¹))

theorem blockActionGauge
    {P R B:Type} [Fintype P] [Fintype R] [Fintype B]
    (x:P→Site n) (d e:P→Fin 4) (rows:R→CurvRow (n:=n)) (cd κ:ℝ)
    (U:Config n) (V Q:B→SU2) (g:Site n→SU2) (l r:B→Site n) :
    blockAction x d e rows cd κ (gauge U g)
      (fun b=>g (l b)*V b*(g (r b))⁻¹) (fun b=>g (l b)*Q b*(g (r b))⁻¹)
      =blockAction x d e rows cd κ U V Q := by
  simp only [blockAction,directWilsonGauge,curvRowValueGauge,noiseCostGauge]

/-- A physical local root domain is mapped by its actual blockwise
gauge transformation; do not assume that all unprotected raw
arrays or arbitrary chart branches lie in that domain. -/
theorem actionMinGauge
    {B:Type} [Fintype B] {P R:Type} [Fintype P] [Fintype R]
    (x:P→Site n) (d e:P→Fin 4) (rows:R→CurvRow (n:=n)) (cd κ:ℝ)
    (tree:Finset (Link n)) (g:Site n→SU2)
    (hg:∀ e∈tree,g e.1=g (advance e.1 e.2))
    (V:B→SU2) (l r:B→Site n) (pred predg:Config n→B→SU2)
    (D Dg:Config n→Prop)
    (hp:∀ U,D U→∀ b,predg (gauge U g) b=g (l b)*pred U b*(g (r b))⁻¹)
    (hD:∀ W,Dg W→D (gauge W (fun x=>(g x)⁻¹)))
    (U:Config n) (hm:OnTreeSlice U tree) (hDU:D U)
    (hmin:∀ W,OnTreeSlice W tree→D W→
      blockAction x d e rows cd κ U V (pred U)≤blockAction x d e rows cd κ W V (pred W)) :
    OnTreeSlice (gauge U g) tree ∧ ∀ W,OnTreeSlice W tree→Dg W→
      blockAction x d e rows cd κ (gauge U g)
        (fun b=>g (l b)*V b*(g (r b))⁻¹) (predg (gauge U g))≤
      blockAction x d e rows cd κ W
        (fun b=>g (l b)*V b*(g (r b))⁻¹) (predg W) := by
  refine ⟨treeSliceGauge U g tree hm hg,?_⟩
  intro W ht hd
  let W0:=gauge W (fun x=>(g x)⁻¹)
  have hW0:OnTreeSlice W0 tree:=treeSliceGauge W _ tree ht (by
    intro e he
    rw [hg e he])
  have hW:gauge W0 g=W:=by
    simpa only [W0,inv_inv] using gaugeInverse W (fun x=>(g x)⁻¹)
  have h1:predg (gauge U g)=fun b=>g (l b)*pred U b*(g (r b))⁻¹ := funext (hp U hDU)
  have h2:predg (gauge W0 g)=fun b=>g (l b)*pred W0 b*(g (r b))⁻¹ := funext (hp W0 (hD W hd))
  rw [←hW,h1,h2,blockActionGauge,blockActionGauge]
  exact hmin W0 hW0 (hD W hd)

end
end XuGap.ActualNativeStationaryActionSum851
#print axioms XuGap.ActualNativeStationaryActionSum851.plaqueSteps_closed
#print axioms XuGap.ActualNativeStationaryActionSum851.directWilsonGauge
#print axioms XuGap.ActualNativeStationaryActionSum851.curvRowValueGauge
#print axioms XuGap.ActualNativeStationaryActionSum851.blockActionGauge
#print axioms XuGap.ActualNativeStationaryActionSum851.actionMinGauge
