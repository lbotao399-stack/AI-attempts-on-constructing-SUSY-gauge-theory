import OriginalActualNativeSignedPathStokes948
import Mathlib.Tactic.Group

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativePredictorGaugeCovariance851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeNonabelianPathStokes948 ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ} [NeZero n]

/-- Literal original native endpoint gauge on positive stored links. -/
def gauge (U:Config n) (g:Site n→SU2) : Config n :=
  fun e=>g e.1*U e*(g (advance e.1 e.2))⁻¹

theorem stepGauge (U:Config n) (g:Site n→SU2) (x:Site n) (s:Step) :
    stepUnit (gauge U g) x s =
      g x*stepUnit U x s*(g (stepEnd x s))⁻¹ := by
  rcases s with j|j
  · rfl
  · simp only [stepUnit,gauge,stepEnd,advance_retreat,mul_inv_rev,inv_inv]
    group

theorem transportGauge (U:Config n) (g:Site n→SU2) (x:Site n) (p:List Step) :
    signedTransport (gauge U g) x p =
      g x*signedTransport U x p*(g (endSigned x p))⁻¹ := by
  induction p generalizing x with
  | nil => simp [signedTransport,endSigned]
  | cons s p ih =>
    simp only [signedTransport,endSigned,stepGauge,ih]
    group

/-- Actual compact SU2 price s=1-Tr/2, as in the original predictor. -/
def groupCost (u:SU2) : ℝ := 1-traceReal (fundamental u)/2

theorem costConjugate (g u:SU2) : groupCost (g*u*g⁻¹)=groupCost u := by
  unfold groupCost traceReal
  rw [fundamental_mul,fundamental_mul,fundamental_inv,Matrix.trace_mul_comm
    (fundamental g*fundamental u) (fundamental g)ᴴ,
    ← Matrix.mul_assoc (fundamental g)ᴴ (fundamental g) (fundamental u),
    fundamental_star_mul,Matrix.one_mul]

/-- Literal original frame objective over actual ordered pair paths,
with the original normalized p0^-2 and order weights. -/
def frameCost {S J:Type} [Fintype S] [Fintype J] (site:S→Site n)
    (path:S→S→J→List Step) (w:J→ℝ) (U:Config n) (h:S→SU2) : ℝ :=
  (∑ x,∑ y,∑ j,w j*groupCost (h x*signedTransport U (site x) (path x y j)*(h y)⁻¹))/
    (Fintype.card S:ℝ)^2

/-- True change of rooted frames under the same actual site gauge,
with common left root correction, not resetting the root frame. -/
def frameGauge {S:Type} (site:S→Site n) (root:S) (g:Site n→SU2) (h:S→SU2) : S→SU2 :=
  fun x=>g (site root)*h x*(g (site x))⁻¹

omit [NeZero n] in
theorem frameGauge_root {S:Type} (site:S→Site n) (root:S) (g:Site n→SU2)
    (h:S→SU2) (hr:h root=1) : frameGauge site root g h root=1 := by
  simp [frameGauge,hr]

omit [NeZero n] in
theorem frameGauge_inverse {S:Type} (site:S→Site n) (root:S) (g:Site n→SU2)
    (h:S→SU2) :
    frameGauge site root g (frameGauge site root (fun x=>(g x)⁻¹) h)=h := by
  funext x
  unfold frameGauge
  simp only [inv_inv]
  group

theorem frameCostGauge {S J:Type} [Fintype S] [Fintype J] (site:S→Site n)
    (path:S→S→J→List Step) (w:J→ℝ)
    (he:∀ x y j,endSigned (site x) (path x y j)=site y)
    (U:Config n) (h:S→SU2) (g:Site n→SU2) (root:S) :
    frameCost site path w (gauge U g) (frameGauge site root g h)=frameCost site path w U h := by
  unfold frameCost
  apply congrArg (fun x:ℝ=>x/(Fintype.card S:ℝ)^2)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  rw [transportGauge,he]
  have hh : frameGauge site root g h x *
        (g (site x)*signedTransport U (site x) (path x y j)*(g (site y))⁻¹) *
        (frameGauge site root g h y)⁻¹ =
      g (site root)*(h x*signedTransport U (site x) (path x y j)*(h y)⁻¹)*(g (site root))⁻¹ := by
    unfold frameGauge
    group
  rw [hh,costConjugate]

/-- Actual root-normalized minimizer predicate for the true objective. -/
def FrameMin {S J:Type} [Fintype S] [Fintype J] (site:S→Site n)
    (path:S→S→J→List Step) (w:J→ℝ) (root:S) (U:Config n) (h:S→SU2) : Prop :=
  h root=1 ∧ ∀ f:S→SU2,f root=1→frameCost site path w U h≤frameCost site path w U f

theorem frameMinGauge {S J:Type} [Fintype S] [Fintype J] (site:S→Site n)
    (path:S→S→J→List Step) (w:J→ℝ)
    (he:∀ x y j,endSigned (site x) (path x y j)=site y)
    (U:Config n) (h:S→SU2) (g:Site n→SU2) (root:S)
    (hm:FrameMin site path w root U h) :
    FrameMin site path w root (gauge U g) (frameGauge site root g h) := by
  refine ⟨frameGauge_root site root g h hm.1,?_⟩
  intro f hf
  let f0:=frameGauge site root (fun x=>(g x)⁻¹) f
  have hf0 : f0 root=1 := frameGauge_root site root _ f hf
  have hfg : frameGauge site root g f0=f := frameGauge_inverse site root g f
  rw [frameCostGauge site path w he U h g root,←hfg,
    frameCostGauge site path w he U f0 g root]
  exact hm.2 f0 hf0

/-- On the genuine protected unique minimizing branch, covariance
of the ACTUAL minimizer follows from its physical objective, not a
new covariance hypothesis on an arbitrary fitted frame. -/
theorem frameUniqueGauge {S J:Type} [Fintype S] [Fintype J] (site:S→Site n)
    (path:S→S→J→List Step) (w:J→ℝ)
    (he:∀ x y j,endSigned (site x) (path x y j)=site y)
    (U:Config n) (h h':S→SU2) (g:Site n→SU2) (root:S)
    (hm:FrameMin site path w root U h)
    (hu:∀ f,FrameMin site path w root (gauge U g) f→f=h') :
    h'=frameGauge site root g h := by
  exact (hu _ (frameMinGauge site path w he U h g root hm)).symm

/-- Actual original connector from two root-normalized frame factors
and a true native ordered physical straight/path sample. -/
def connector {S T I:Type} (site:S→Site n) (_site':T→Site n)
    (left:I→S) (right:I→T) (path:I→List Step)
    (U:Config n) (h:S→SU2) (h':T→SU2) (i:I) : SU2 :=
  h (left i)*signedTransport U (site (left i)) (path i)*(h' (right i))⁻¹

theorem connectorGauge {S T I:Type} (site:S→Site n) (site':T→Site n)
    (left:I→S) (right:I→T) (path:I→List Step)
    (he:∀ i,endSigned (site (left i)) (path i)=site' (right i))
    (U:Config n) (h:S→SU2) (h':T→SU2) (g:Site n→SU2) (root:S) (root':T) (i:I) :
    connector site site' left right path (gauge U g) (frameGauge site root g h)
      (frameGauge site' root' g h') i =
      g (site root)*connector site site' left right path U h h' i*(g (site' root'))⁻¹ := by
  unfold connector frameGauge
  rw [transportGauge,he]
  group

/-- Original weighted group-mean objective (positive native bond
sample weight and original order retained). -/
def bondCost {I:Type} [Fintype I] (X:I→SU2) (w:I→ℝ) (Q:SU2) : ℝ :=
  ∑ i,w i*groupCost (X i*Q⁻¹)

theorem bondCostGauge {I:Type} [Fintype I] (X:I→SU2) (w:I→ℝ)
    (Q l r:SU2) : bondCost (fun i=>l*X i*r⁻¹) w (l*Q*r⁻¹)=bondCost X w Q := by
  unfold bondCost
  apply Finset.sum_congr rfl
  intro i _
  have h : (l*X i*r⁻¹)*(l*Q*r⁻¹)⁻¹=l*(X i*Q⁻¹)*l⁻¹ := by group
  rw [h,costConjugate]

def BondMin {I:Type} [Fintype I] (X:I→SU2) (w:I→ℝ) (Q:SU2) : Prop :=
  ∀ q:SU2,bondCost X w Q≤bondCost X w q

theorem bondMinGauge {I:Type} [Fintype I] (X:I→SU2) (w:I→ℝ)
    (Q l r:SU2) (hm:BondMin X w Q) :
    BondMin (fun i=>l*X i*r⁻¹) w (l*Q*r⁻¹) := by
  intro q
  let q0:=l⁻¹*q*r
  have hq:l*q0*r⁻¹=q:=by dsimp [q0]; group
  rw [bondCostGauge,← hq,bondCostGauge]
  exact hm q0

/-- Actual protected unique group-mean predictor covariance after
true connector samples are transformed at their actual root endpoints. -/
theorem bondUniqueGauge {I:Type} [Fintype I] (X:I→SU2) (w:I→ℝ)
    (Q Q' l r:SU2) (hm:BondMin X w Q)
    (hu:∀ q,BondMin (fun i=>l*X i*r⁻¹) w q→q=Q') :
    Q'=l*Q*r⁻¹ := (hu _ (bondMinGauge X w Q l r hm)).symm

end
end XuGap.ActualNativePredictorGaugeCovariance851
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.stepGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.transportGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.costConjugate
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.frameGauge_root
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.frameGauge_inverse
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.frameCostGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.frameMinGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.frameUniqueGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.connectorGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.bondCostGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.bondMinGauge
#print axioms XuGap.ActualNativePredictorGaugeCovariance851.bondUniqueGauge
