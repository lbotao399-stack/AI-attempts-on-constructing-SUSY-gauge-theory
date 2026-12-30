import OriginalActualFrameQuaternionCenter851
import OriginalActualFrameSqrtChart851
import Mathlib.Tactic

/-! Actual right transport of the physical SU2 pair in the
protected frame objective. The chart is the actual unit quaternion,
not an independently chosen Hessian field. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualRepairCompactAngle851 ActualRepairClippedField851 ActualNativeQuaternionChord851
 ActualNativeCurvatureChord851 ActualFrameRowMinimizer851 ActualFrameSqrtChart851
open scoped Matrix BigOperators
noncomputable section

def rightQuaternionMatrix (u:SU2):Matrix (Fin 4) (Fin 4) ℝ:=
  let a:=qvec u 0;let b:=qvec u 1;let c:=qvec u 2;let d:=qvec u 3
  !![a,-b,-c,-d;b,a,d,-c;c,-d,a,b;d,c,-b,a]

theorem actualQuaternionRight (u v:SU2)(i:Fin 4):
    (rightQuaternionMatrix v *ᵥ WithLp.ofLp (qvec u)) i=qvec (u*v) i:=by
  have hu:=fundamentalQuat u
  have hv:=fundamentalQuat v
  fin_cases i <;>
    simp only [rightQuaternionMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four,qvec,WithLp.ofLp_toLp] <;>
    rw [fund_mul] <;> rw [hu,hv] <;>
    simp [quat,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im] <;> ring

theorem qvecOneScalar:qvec (1:SU2) 0=1:=by
  norm_num [qvec,show fundamental (1:SU2)=(1:Mat2) from rfl]

theorem qvecCoordWeak (u:SU2)(δ:ℝ)(h:chord u≤δ)(i:Fin 4):
    |qvec u i-qvec (1:SU2) i|≤δ:=by
  have hh:=PiLp.norm_apply_le (qvec u-qvec 1) i
  rw [chordEuclidean] at hh
  have h1:|qvec u i-qvec (1:SU2) i|≤chord u:=by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using hh
  exact h1.trans h

theorem rightQuaternionWeak (u:SU2)(δ:ℝ)(_hδ:0≤δ)(h:chord u≤δ)(i j:Fin 4):
    |rightQuaternionMatrix u i j-(1:Matrix (Fin 4) (Fin 4) ℝ) i j|≤δ:=by
  have h0:=qvecCoordWeak u δ h 0
  have h1:=qvecCoordWeak u δ h 1
  have h2:=qvecCoordWeak u δ h 2
  have h3:=qvecCoordWeak u δ h 3
  rw [qvecOneScalar] at h0
  have hq1:qvec (1:SU2) 1=0:=qvecOneImaginary 0
  have hq2:qvec (1:SU2) 2=0:=qvecOneImaginary 1
  have hq3:qvec (1:SU2) 3=0:=qvecOneImaginary 2
  rw [hq1,sub_zero] at h1
  rw [hq2,sub_zero] at h2
  rw [hq3,sub_zero] at h3
  fin_cases i <;> fin_cases j <;> simp [rightQuaternionMatrix,abs_neg,h0,h1,h2,h3]

def chartRead (z:ZVec):Fin 4→ℝ:=Fin.cases (qScalar z) z
def chartD (z:ZVec)(j:Fin 3):Fin 4→ℝ:=Fin.cases (qScalarD z j) (fun i=>if i=j then 1 else 0)
def chartDD (z:ZVec)(j k:Fin 3):Fin 4→ℝ:=Fin.cases (qScalarDD z j k) (fun _=>0)

theorem chartReadDerivative (z:ZVec)(j:Fin 3)(h:squareSum z<1)(i:Fin 4):
    HasDerivAt (fun u:ℝ=>chartRead (coordShift z j u) i) (chartD z j i) 0:=by
  refine Fin.cases ?_ (fun k=>?_) i
  · exact actualScalarD z j h
  · exact coordShiftRead z k j

theorem chartDSecondDerivative (z:ZVec)(j k:Fin 3)(h:squareSum z<1)(i:Fin 4):
    HasDerivAt (fun u:ℝ=>chartD (coordShift z k u) j i) (chartDD z j k i) 0:=by
  refine Fin.cases ?_ (fun l=>?_) i
  · exact actualScalarDD z j k h
  · exact hasDerivAt_const 0 (if l=j then (1:ℝ) else 0)

def physicalPair (W:SU2)(z w:ZVec):ℝ:=
  1 - ∑ i:Fin 4,∑ j:Fin 4,rightQuaternionMatrix W i j * chartRead z j * chartRead w i

theorem chartUnitGroup (z:ZVec)(h:squareSum z<1):
    (qScalar z)^2+(z 0)^2+(z 1)^2+(z 2)^2=1:=by
  have he:qScalar z^2=1-squareSum z:=Real.sq_sqrt (by linarith)
  rw [he]
  unfold squareSum
  rw [Fin.sum_univ_three]
  ring

def nativeChartGroup (z:ZVec)(h:squareSum z<1):SU2:=
  unitQuat (qScalar z) (z 0) (z 1) (z 2) (chartUnitGroup z h)

theorem nativeChartRead (z:ZVec)(h:squareSum z<1)(i:Fin 4):
    qvec (nativeChartGroup z h) i=chartRead z i:=by
  have he:fundamental (nativeChartGroup z h)=quat (qScalar z) (z 0) (z 1) (z 2):=unitQuat_fund _ _ _ _ _
  fin_cases i
  all_goals simp [qvec,he,quat,chartRead]
  all_goals rfl

theorem physicalPairExact (W:SU2)(z w:ZVec)(hz:squareSum z<1)(hw:squareSum w<1):
    physicalPair W z w=chord (nativeChartGroup z hz * W * (nativeChartGroup w hw)⁻¹)^2/2:=by
  let g:=nativeChartGroup z hz
  let h:=nativeChartGroup w hw
  have he:=chord_sq (g*W*h⁻¹)
  rw [relativeTraceDot (g*W) h] at he
  have hs:(∑ i:Fin 4,∑ j:Fin 4,rightQuaternionMatrix W i j * chartRead z j * chartRead w i)=
      ∑ i:Fin 4,qvec (g*W) i*qvec h i:=by
    apply Finset.sum_congr rfl
    intro i _
    rw [←actualQuaternionRight g W i]
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [nativeChartRead z hz j,nativeChartRead w hw i]
  unfold physicalPair
  rw [hs,Fin.sum_univ_four]
  change _=chord (g*W*h⁻¹)^2/2
  simp [qvec]
  linarith

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.actualQuaternionRight
#print axioms XuGap.ActualFramePhysicalPair851.rightQuaternionWeak
#print axioms XuGap.ActualFramePhysicalPair851.chartReadDerivative
#print axioms XuGap.ActualFramePhysicalPair851.chartDSecondDerivative
#print axioms XuGap.ActualFramePhysicalPair851.physicalPairExact
