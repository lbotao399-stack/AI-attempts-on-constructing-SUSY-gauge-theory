import OriginalActualFramePhysicalPair851
import Mathlib.Tactic

/-! The actual compact global minimizer enters the very same
positive quaternion chart used by the physical Hessian. A
uniform mean is not assumed close a priori. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
 ActualNativeQuaternionChord851 ActualPredictorTrueMean851 ActualFrameRowMinimizer851
 ActualRepairPathCompatibility851 ActualFrameSqrtChart851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

omit [DecidableEq I] in theorem siteMeanNearActual (h:I→SU2)(x0:I)(D:ℝ)(_hD:0≤D)
    (hnear:∀i,chord (h i*(h x0)⁻¹)≤D):‖siteMean h-qvec (h x0)‖≤D:=by
  let p:ℝ:=Fintype.card I
  have hp:0<p:=by dsimp [p];exact_mod_cast Fintype.card_pos
  have hsum:(∑i:I,p⁻¹)=1:=by rw [Finset.sum_const,nsmul_eq_mul];exact mul_inv_cancel₀ hp.ne'
  have he:siteMean h-qvec (h x0)=∑i:I,p⁻¹ • (qvec (h i)-qvec (h x0)):=by
    unfold siteMean actualAvg
    change (∑i:I,p⁻¹ • qvec (h i))-qvec (h x0)=_
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hsum,one_smul]
  rw [he]
  calc
    _≤∑i:I,‖p⁻¹ • (qvec (h i)-qvec (h x0))‖:=norm_sum_le _ _
    _≤∑i:I,p⁻¹*D:=by
      apply Finset.sum_le_sum;intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),relativeChordEuclidean]
      exact mul_le_mul_of_nonneg_left (hnear i) (inv_nonneg.mpr hp.le)
    _=_:=by rw [←Finset.sum_mul,hsum,one_mul]

theorem actualProtectedCenterSmall
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)
    (δ:ℝ)(hδ:0≤δ)(hsmall:6*δ<1)(hW:∀i j o,chord (W i j o)≤δ):
    ∃hn:siteMean h≠0,∀i,chord ((normalizedGroup (siteMean h) hn)⁻¹*h i)≤18*δ:=by
  obtain ⟨x0,hpt⟩:=actualRowPointwiseCluster W w hw hs rev hWrev hwrev hself h hmin δ hδ (by linarith) hW
  have hm:=siteMeanNearActual h x0 (6*δ) (by positivity) hpt
  have hn:siteMean h≠0:=by
    intro hz
    rw [hz,zero_sub,norm_neg,qvecNorm] at hm
    linarith
  refine ⟨hn,fun i=>?_⟩
  let s:=normalizedGroup (siteMean h) hn
  have hnorm:=normalizedNearest (siteMean h) hn (h x0)
  have hs0:‖qvec s-qvec (h x0)‖≤12*δ:=by
    have hm':‖qvec (h x0)-siteMean h‖≤6*δ:=by rwa [norm_sub_rev]
    have ht:‖qvec s-siteMean h‖≤6*δ:=hnorm.trans hm'
    calc
      _=‖(qvec s-siteMean h)+(siteMean h-qvec (h x0))‖:=by congr 1;abel
      _≤‖qvec s-siteMean h‖+‖siteMean h-qvec (h x0)‖:=norm_add_le _ _
      _≤_:=by linarith
  have hturn:s⁻¹*h i=s⁻¹*(h i*s⁻¹)*(s⁻¹)⁻¹:=by group
  change chord (s⁻¹*h i)≤_
  rw [hturn,chordConj,←relativeChordEuclidean]
  have hqi:‖qvec (h i)-qvec (h x0)‖≤6*δ:=by rw [relativeChordEuclidean];exact hpt i
  calc
    _=‖(qvec (h i)-qvec (h x0))+(qvec (h x0)-qvec s)‖:=by congr 1;abel
    _≤‖qvec (h i)-qvec (h x0)‖+‖qvec (h x0)-qvec s‖:=norm_add_le _ _
    _≤_:=by rw [norm_sub_rev (qvec (h x0)) (qvec s)];linarith

def groupImag (u:SU2):ZVec:=fun j=>qvec u j.succ

omit [Fintype I] [Nonempty I] [DecidableEq I] in theorem actualGroupImagChart (u:SU2)(δ:ℝ)
    (hs:δ<1)(hu:chord u≤δ):
    ∃h:squareSum (groupImag u)<1,nativeChartGroup (groupImag u) h=u:=by
  have h0:=qvecCoordWeak u δ hu 0
  rw [qvecOneScalar] at h0
  have hpos:0<qvec u 0:=by linarith [(abs_le.mp h0).1]
  have hnorm:(qvec u 0)^2+squareSum (groupImag u)=1:=by
    rw [squareSum,Fin.sum_univ_three]
    simpa [qvec,groupImag,add_assoc] using physicalUnitNorm u
  have hsum:squareSum (groupImag u)<1:=by nlinarith [sq_pos_of_pos hpos]
  refine ⟨hsum,qvecInjective ?_⟩
  apply PiLp.ext
  intro i
  rw [nativeChartRead]
  refine Fin.cases ?_ (fun j=>?_) i
  · change qScalar (groupImag u)=qvec u 0
    have he:qScalar (groupImag u)^2=1-squareSum (groupImag u):=Real.sq_sqrt (by linarith)
    have hh:qScalar (groupImag u)^2=(qvec u 0)^2:=he.trans (by linarith only [hnorm])
    exact (sq_eq_sq₀ (show 0≤qScalar (groupImag u) from Real.sqrt_nonneg _) hpos.le).mp hh
  · rfl

theorem actualProtectedCenteredChart
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)
    (δ:ℝ)(hδ:0≤δ)(hsmall:18*δ<1)(hW:∀i j o,chord (W i j o)≤δ):
    ∃(hn:siteMean h≠0)(z:I→ZVec)(hz:∀i,squareSum (z i)<1),
      (∀i,nativeChartGroup (z i) (hz i)=(normalizedGroup (siteMean h) hn)⁻¹*h i) ∧
      (∀i k,|z i k|≤18*δ) ∧ (∀k,∑i:I,z i k=0):=by
  obtain ⟨hn,hweak⟩:=actualProtectedCenterSmall W w hw hs rev hWrev hwrev hself h hmin δ hδ (by linarith) hW
  let g:I→SU2:=fun i=>(normalizedGroup (siteMean h) hn)⁻¹*h i
  let z:I→ZVec:=fun i=>groupImag (g i)
  have hchart:∀i,∃h:squareSum (z i)<1,nativeChartGroup (z i) h=g i:=fun i=>
    actualGroupImagChart (g i) (18*δ) hsmall (hweak i)
  choose hz hre using hchart
  refine ⟨hn,z,hz,hre,?_,?_⟩
  · intro i k
    have he:=qvecCoordWeak (g i) (18*δ) (hweak i) k.succ
    rw [qvecOneImaginary,sub_zero] at he
    exact he
  · exact actualMeanZeroCenter h hn

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.actualProtectedCenterSmall
#print axioms XuGap.ActualFramePhysicalPair851.actualGroupImagChart
#print axioms XuGap.ActualFramePhysicalPair851.actualProtectedCenteredChart
