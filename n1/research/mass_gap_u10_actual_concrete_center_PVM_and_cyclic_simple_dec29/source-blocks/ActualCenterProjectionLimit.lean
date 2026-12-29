import XuGap.ActualCenterReadCauchy
import XuGap.ActualCenterStrongLimit
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
 (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
structure ActualCenterProjectionData (A:Set X) where
  proj:H→L[ℂ]H
  contraction:‖proj‖≤1
  approx:ℕ→(C_c(X,ℝ))
  bounded:∀ n x,0≤approx n x ∧ approx n x≤1
  L2read:∀ i,Tendsto (fun n=>eLpNorm (fun x=>approx n x-actualCenterIndicator A x) 2
     (actualCenterScalarMeasure T (w i))) atTop (𝓝 0)
  strong:∀ v:H,Tendsto (fun n=>T (actualCenterRealContinuous (approx n)) v) atTop (𝓝 (proj v))
include hT hw in
theorem actualCenterProjectionData_exists (A:Set X) (hA:MeasurableSet A):
    Nonempty (ActualCenterProjectionData T w A):=by
  obtain ⟨f,hF,hLim⟩:=actualCenterCommonApprox T w A hA
  let B:=fun n=>T (actualCenterRealContinuous (f n))
  have hB(n:ℕ):‖B n‖≤1:=by
    apply (hT _).trans
    apply (ContinuousMap.norm_le _ (by norm_num:0≤(1:ℝ))).2
    intro x
    change ‖((f n x:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hF n x).1]
    exact (hF n x).2
  have hC(i:ℕ):CauchySeq (fun n=>B n (w i)):=
    actualCenterReadCauchy T (w i) A hA f (hLim i)
  obtain ⟨P,hP,hS⟩:=actualCenterStrongLimit_exists B hB w hw hC
  exact ⟨⟨P,hP,f,hF,hLim,hS⟩⟩
include hT hw in
def actualCenterProjectionData (A:Set X) (hA:MeasurableSet A):ActualCenterProjectionData T w A:=
  Classical.choice (actualCenterProjectionData_exists T hT w hw A hA)
include hT hw in
def actualCenterProjection (A:Set X):H→L[ℂ]H:=by
  classical
  exact if hA:MeasurableSet A then (actualCenterProjectionData T hT w hw A hA).proj else 0
include hT hw in
theorem actualCenterProjection_read (A:Set X) (hA:MeasurableSet A):
    actualCenterProjection T hT w hw A=(actualCenterProjectionData T hT w hw A hA).proj:=by
  classical
  simp [actualCenterProjection,hA]
#print axioms XuGap.actualCenterProjectionData_exists
#print axioms XuGap.actualCenterProjection_read
end XuGap
