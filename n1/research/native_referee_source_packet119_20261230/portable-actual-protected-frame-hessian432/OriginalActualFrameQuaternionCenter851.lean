import OriginalActualFrameSupCluster851
import Mathlib.Tactic

/-! Exact original SU2 common-left quaternion mean centering. The
group product is a true real linear map in the second quaternion
argument; normalized group mean turns the average exactly scalar.
The physical rooted minimizer is unchanged. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairCompactAngle851 ActualRepairClippedField851 ActualPredictorTrueMean851
open scoped Matrix BigOperators
noncomputable section

theorem qvecInjective:Function.Injective qvec:=by
  intro u v h
  have hz:chord (u*v⁻¹)=0:=by rw [←relativeChordEuclidean,h,sub_self,norm_zero]
  have hg:=chordZero _ hz
  calc
    u=(u*v⁻¹)*v:=by group
    _=v:=by rw [hg,one_mul]

theorem fundamentalQuat (u:SU2):
    fundamental u=quat (qvec u 0) (qvec u 1) (qvec u 2) (qvec u 3):=by
  have hu:(qvec u 0)^2+(qvec u 1)^2+(qvec u 2)^2+(qvec u 3)^2=1:=by
    simpa [qvec] using physicalUnitNorm u
  let v:=unitQuat (qvec u 0) (qvec u 1) (qvec u 2) (qvec u 3) hu
  have hv:fundamental v=quat (qvec u 0) (qvec u 1) (qvec u 2) (qvec u 3):=unitQuat_fund _ _ _ _ _
  have he:qvec v=qvec u:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [qvec,hv,quat]
  rw [qvecInjective he] at hv
  exact hv

def leftQuaternionMatrix (u:SU2):Matrix (Fin 4) (Fin 4) ℝ:=
  let a:=qvec u 0;let b:=qvec u 1;let c:=qvec u 2;let d:=qvec u 3
  !![a,-b,-c,-d;b,a,-d,c;c,d,a,-b;d,-c,b,a]

def quaternionLeft (u:SU2):QSpace→ₗ[ℝ]QSpace where
  toFun v:=WithLp.toLp 2 (leftQuaternionMatrix u *ᵥ WithLp.ofLp v)
  map_add' v w:=by
    apply PiLp.ext
    intro i
    change (leftQuaternionMatrix u *ᵥ (WithLp.ofLp v+WithLp.ofLp w)) i=
      ((leftQuaternionMatrix u *ᵥ WithLp.ofLp v)+(leftQuaternionMatrix u *ᵥ WithLp.ofLp w)) i
    rw [Matrix.mulVec_add]
  map_smul' c v:=by
    apply PiLp.ext
    intro i
    change (leftQuaternionMatrix u *ᵥ (c • WithLp.ofLp v)) i=
      c*(leftQuaternionMatrix u *ᵥ WithLp.ofLp v) i
    rw [Matrix.mulVec_smul]
    rfl

theorem actualQuaternionLeft (u v:SU2):quaternionLeft u (qvec v)=qvec (u*v):=by
  apply PiLp.ext
  intro i
  have hu:=fundamentalQuat u
  have hv:=fundamentalQuat v
  change (leftQuaternionMatrix u *ᵥ WithLp.ofLp (qvec v)) i=qvec (u*v) i
  fin_cases i <;>
    simp only [leftQuaternionMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four,qvec,WithLp.ofLp_toLp] <;>
    rw [fund_mul] <;> rw [hu,hv] <;>
    simp [quat,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im ] <;> ring

variable {I:Type}[Fintype I][Nonempty I]

omit [Nonempty I] in theorem actualLeftMeanRead (g:SU2)(h:I→SU2)(w:I→ℝ):
    actualAvg (fun i=>g*h i) w=quaternionLeft g (actualAvg h w):=by
  unfold actualAvg
  rw [map_sum]
  simp only [map_smul,actualQuaternionLeft]

omit [Nonempty I] in theorem actualCenteredMean (h:I→SU2)(w:I→ℝ)(hn:actualAvg h w≠0):
    actualAvg (fun i=>(normalizedGroup (actualAvg h w) hn)⁻¹*h i) w=
      ‖actualAvg h w‖ • qvec (1:SU2):=by
  let A:=actualAvg h w
  let s:=normalizedGroup A hn
  change actualAvg (fun i=>s⁻¹*h i) w=‖A‖ • qvec (1:SU2)
  have ha:A=‖A‖ • qvec s:=by
    rw [normalizedGroupRead,normalizedVector,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul]
  rw [actualLeftMeanRead]
  change quaternionLeft s⁻¹ A=_
  conv_lhs=>rw [ha]
  rw [map_smul,actualQuaternionLeft,inv_mul_cancel]

theorem qvecOneImaginary (k:Fin 3):qvec (1:SU2) k.succ=0:=by
  fin_cases k
  all_goals norm_num [qvec,show fundamental (1:SU2)=(1:Mat2) from rfl]
  all_goals rfl

theorem actualMeanZeroCenter (h:I→SU2)(hn:siteMean h≠0):
    ∀k:Fin 3,∑ i:I,qvec ((normalizedGroup (siteMean h) hn)⁻¹*h i) k.succ=0:=by
  intro k
  have hh:=congrArg (fun v:QSpace=>v k.succ) (actualCenteredMean h (fun _=>(Fintype.card I:ℝ)⁻¹) hn)
  change ((actualAvg (fun i=>(normalizedGroup (siteMean h) hn)⁻¹*h i) (fun _=>(Fintype.card I:ℝ)⁻¹)) k.succ)=_ at hh
  simp [actualAvg,PiLp.smul_apply,qvecOneImaginary,←Finset.mul_sum] at hh
  exact hh

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.fundamentalQuat
#print axioms XuGap.ActualFrameRowMinimizer851.actualQuaternionLeft
#print axioms XuGap.ActualFrameRowMinimizer851.actualCenteredMean
#print axioms XuGap.ActualFrameRowMinimizer851.actualMeanZeroCenter
