import OriginalActualRepairCompactAngle851
import OriginalActualNativeQuaternionChord851
import ActualOldNativePredictorMeanBranchCore432
import OriginalActualRepairClippedField851
import Mathlib.Tactic

/-! Original actual compact Q-bond minimizer: the quaternion average
has a unique normalized direction on the genuine successful mean
branch. Prove the nearest-point comparison from actual SU2
coordinates, not an independently supplied hNear. -/
namespace XuGap.ActualPredictorTrueMean851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairCompactAngle851 ActualPredictorBranchChord851
open scoped Matrix BigOperators InnerProductSpace
noncomputable section
abbrev QSpace:=EuclideanSpace ℝ (Fin 4)

theorem qvecNorm (u:SU2):‖qvec u‖=1:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  simpa [qvec] using physicalUnitNorm u

theorem qvecSphere (z:QSpace)(h:‖z‖=1):∃u:SU2,qvec u=z:=by
  have hz:z 0^2+z 1^2+z 2^2+z 3^2=1:=by
    have hh:=congrArg (fun s:ℝ=>s^2) h
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four] at hh
    simpa using hh
  refine ⟨unitQuat (z 0) (z 1) (z 2) (z 3) hz,?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [qvec,unitQuat_fund,quat,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im]

def normalizedVector (z:QSpace):QSpace := ‖z‖⁻¹ • z

theorem normalizedVectorNorm (z:QSpace)(hz:z≠0):‖normalizedVector z‖=1:=by
  unfold normalizedVector
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

def normalizedGroup (z:QSpace)(hz:z≠0):SU2:=
  Classical.choose (qvecSphere (normalizedVector z) (normalizedVectorNorm z hz))

theorem normalizedGroupRead (z:QSpace)(hz:z≠0):
    qvec (normalizedGroup z hz)=normalizedVector z:=
  Classical.choose_spec (qvecSphere _ (normalizedVectorNorm z hz))

theorem normalizedNearest (z:QSpace)(hz:z≠0)(u:SU2):
    ‖qvec (normalizedGroup z hz)-z‖≤‖qvec u-z‖:=by
  rw [normalizedGroupRead]
  have hn:0<‖z‖:=norm_pos_iff.mpr hz
  have hdist:‖normalizedVector z-z‖=|1-‖z‖|:=by
    unfold normalizedVector
    rw [show ‖z‖⁻¹ • z-z=(‖z‖⁻¹-1) • z by rw [sub_smul,one_smul],norm_smul,
      Real.norm_eq_abs]
    calc
      _=abs ((‖z‖⁻¹-1)*‖z‖):=by rw [abs_mul,abs_of_nonneg (norm_nonneg z)]
      _=_:=by rw [sub_mul,inv_mul_cancel₀ hn.ne',one_mul]
  rw [hdist]
  have h:=abs_norm_sub_norm_le (qvec u) z
  rw [qvecNorm] at h
  exact h

variable {I:Type}[Fintype I]
def actualAvg (X:I→SU2)(w:I→ℝ):QSpace:=∑ i,w i • qvec (X i)

theorem actualAvgNear (X:I→SU2)(w:I→ℝ)(hw:∀i,0≤w i)(hs:∑ i,w i=1):
    ‖actualAvg X w-qvec 1‖≤∑ i,w i*chord (X i):=by
  unfold actualAvg
  have h:(∑ i,w i • qvec (X i))-qvec 1=∑ i,w i • (qvec (X i)-qvec 1):=by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hs,one_smul]
  rw [h]
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i),chordEuclidean]

theorem actualAvgNonzero (X:I→SU2)(w:I→ℝ)(hw:∀i,0≤w i)(hs:∑ i,w i=1)
    (hsmall:∑ i,w i*chord (X i)<1):actualAvg X w≠0:=by
  intro hz
  have h:=actualAvgNear X w hw hs
  rw [hz,zero_sub,norm_neg,qvecNorm] at h
  linarith

theorem actualMeanChord (X:I→SU2)(w:I→ℝ)(hw:∀i,0≤w i)(hs:∑ i,w i=1)
    (hz:actualAvg X w≠0):
    chord (normalizedGroup (actualAvg X w) hz)≤2*(∑ i,w i*chord (X i)):=by
  exact meanBranchEuclidean qvec X w hw hs _ chordEuclidean (normalizedNearest _ hz 1)

def actualObjective (X:I→SU2)(w:I→ℝ)(q:SU2):ℝ:=
  ∑ i,w i*chord (q*(X i)⁻¹)^2

theorem actualObjectiveRead (X:I→SU2)(w:I→ℝ)(hs:∑ i,w i=1)(q:SU2):
    actualObjective X w q=2-2*⟪qvec q,actualAvg X w⟫_ℝ:=by
  unfold actualObjective actualAvg
  simp_rw [←relativeChordEuclidean,norm_sub_sq_real,qvecNorm]
  rw [inner_sum]
  simp_rw [real_inner_smul_right]
  calc
    _=∑ i,w i*2-∑ i,2*(w i*⟪qvec q,qvec (X i)⟫_ℝ):=by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=_:=by rw [←Finset.sum_mul,hs,one_mul,←Finset.mul_sum]

theorem actualObjectiveGap (X:I→SU2)(w:I→ℝ)(hs:∑ i,w i=1)
    (hz:actualAvg X w≠0)(q:SU2):
    actualObjective X w q-actualObjective X w (normalizedGroup (actualAvg X w) hz)=
      ‖actualAvg X w‖*chord (q*(normalizedGroup (actualAvg X w) hz)⁻¹)^2:=by
  let A:=actualAvg X w
  let Q:=normalizedGroup A hz
  change actualObjective X w q-actualObjective X w Q=‖A‖*chord (q*Q⁻¹)^2
  have hA:A=‖A‖ • qvec Q:=by
    rw [normalizedGroupRead,normalizedVector,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
  rw [actualObjectiveRead X w hs,actualObjectiveRead X w hs,←relativeChordEuclidean,norm_sub_sq_real,qvecNorm,qvecNorm]
  change 2-2*⟪qvec q,A⟫_ℝ-(2-2*⟪qvec Q,A⟫_ℝ)=_
  have hq:⟪qvec q,A⟫_ℝ=‖A‖*⟪qvec q,qvec Q⟫_ℝ:=by
    conv_lhs=>rw [hA]
    rw [real_inner_smul_right]
  have hQQ:⟪qvec Q,A⟫_ℝ=‖A‖:=by
    conv_lhs=>rw [hA]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,qvecNorm]
    ring
  rw [hq,hQQ]
  ring

theorem actualUniqueMean (X:I→SU2)(w:I→ℝ)(hs:∑ i,w i=1)
    (hz:actualAvg X w≠0)(q:SU2):
    actualObjective X w (normalizedGroup (actualAvg X w) hz)≤actualObjective X w q ∧
      (actualObjective X w q=actualObjective X w (normalizedGroup (actualAvg X w) hz) →
        q=normalizedGroup (actualAvg X w) hz):=by
  have h:=actualObjectiveGap X w hs hz q
  have hp:0<‖actualAvg X w‖:=norm_pos_iff.mpr hz
  constructor
  · have hnonneg:0≤‖actualAvg X w‖*chord (q*(normalizedGroup (actualAvg X w) hz)⁻¹)^2:=by positivity
    linarith only [h,hnonneg]
  · intro he
    rw [he,sub_self] at h
    have hzero:chord (q*(normalizedGroup (actualAvg X w) hz)⁻¹)=0:=by
      have hs:chord (q*(normalizedGroup (actualAvg X w) hz)⁻¹)^2=0:=(mul_eq_zero.mp h.symm).resolve_left hp.ne'
      exact (mul_self_eq_zero.mp (by simpa [pow_two] using hs))
    have hg:=ActualRepairClippedField851.chordZero _ hzero
    calc
      q=(q*(normalizedGroup (actualAvg X w) hz)⁻¹)*normalizedGroup (actualAvg X w) hz:=by group
      _=_:=by rw [hg,one_mul]

theorem actualSuccessfulMeanGap (X:I→SU2)(w:I→ℝ)(hs:∑ i,w i=1)
    (δ:ℝ)(hδ:δ<1)(hpass:∃q:SU2,actualObjective X w q/2<δ):
    1-δ<‖actualAvg X w‖ ∧ actualAvg X w≠0:=by
  obtain ⟨q,hq⟩:=hpass
  rw [actualObjectiveRead X w hs q] at hq
  have hb:=real_inner_le_norm (qvec q) (actualAvg X w)
  rw [qvecNorm,one_mul] at hb
  have hgap:1-δ<‖actualAvg X w‖:=by linarith
  refine ⟨hgap,?_⟩
  intro hz
  rw [hz,norm_zero] at hgap
  linarith

end
end XuGap.ActualPredictorTrueMean851
#print axioms XuGap.ActualPredictorTrueMean851.qvecSphere
#print axioms XuGap.ActualPredictorTrueMean851.normalizedNearest
#print axioms XuGap.ActualPredictorTrueMean851.actualAvgNonzero
#print axioms XuGap.ActualPredictorTrueMean851.actualMeanChord

#print axioms XuGap.ActualPredictorTrueMean851.actualObjectiveGap
#print axioms XuGap.ActualPredictorTrueMean851.actualUniqueMean

#print axioms XuGap.ActualPredictorTrueMean851.actualSuccessfulMeanGap
