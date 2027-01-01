import OriginalActualFrameClusterPrice851
import Mathlib.Tactic

/-! Genuine pointwise compact frame cluster on the original protected
pair minimum. The averaged pair estimate alone is insufficient; use
the actual frozen one-site normalized quaternion mean, including its
self endpoint. No external near-point condition on the minimizer. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][Fintype J]

def rowWeight (w:J→ℝ)(z:I×J):ℝ:=(Fintype.card I:ℝ)⁻¹*w z.2
def rowTarget (W:I→I→J→SU2)(h:I→SU2)(i:I)(z:I×J):SU2:=h z.1*(W i z.1 z.2)⁻¹
def rowMean (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i:I):QSpace:=
  actualAvg (rowTarget W h i) (rowWeight w)

theorem rowWeightSum (w:J→ℝ)(hs:∑o,w o=1):∑z:I×J,rowWeight w z=1:=by
  unfold rowWeight
  rw [Fintype.sum_prod_type]
  calc
    _=∑ i:I,(Fintype.card I:ℝ)⁻¹:=by
      apply Finset.sum_congr rfl
      intro i _
      change (∑o:J,(Fintype.card I:ℝ)⁻¹*w o)=(Fintype.card I:ℝ)⁻¹
      rw [←Finset.mul_sum,hs,mul_one]
    _=_:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_inv_cancel₀
      exact_mod_cast Fintype.card_ne_zero

omit [Nonempty I] in theorem rowObjectiveRead (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i:I)(q:SU2):
    actualObjective (rowTarget W h i) (rowWeight w) q=(Fintype.card I:ℝ)⁻¹*frozenRow W w h i q:=by
  unfold actualObjective rowTarget rowWeight frozenRow
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro o _
  have he:q*(h j*(W i j o)⁻¹)⁻¹=q*W i j o*(h j)⁻¹:=by group
  rw [he];ring

theorem rowMeanNear (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (h:I→SU2)(i:I)(δ:ℝ)(_hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ):
    ‖rowMean W w h i-siteMean h‖≤δ:=by
  have hp:0≤(Fintype.card I:ℝ)⁻¹:=by positivity
  have hsite:siteMean h=∑z:I×J,rowWeight w z • qvec (h z.1):=by
    unfold siteMean actualAvg rowWeight
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro j _
    simp only [←Finset.sum_smul,←Finset.mul_sum,hs,mul_one]
  rw [hsite]
  unfold rowMean actualAvg
  rw [←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  calc
    _≤∑z:I×J,‖rowWeight w z • (qvec (rowTarget W h i z)-qvec (h z.1))‖:=norm_sum_le _ _
    _≤∑z:I×J,rowWeight w z*δ:=by
      apply Finset.sum_le_sum;intro z _
      have hz:0≤rowWeight w z:=mul_nonneg hp (hw z.2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz,relativeChordEuclidean]
      apply mul_le_mul_of_nonneg_left _ hz
      unfold rowTarget
      rw [chordConj,chordInv]
      exact hW i z.1 z.2
    _=_:=by rw [←Finset.sum_mul,rowWeightSum w hs,one_mul]

omit [Nonempty I] in theorem rowMeanNonzero (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i x0:I)(δ:ℝ)
    (hδ:3*δ<1)(hnear:‖rowMean W w h i-qvec (h x0)‖≤3*δ):
    rowMean W w h i≠0:=by
  intro hz
  rw [hz,zero_sub,norm_neg,qvecNorm] at hnear
  linarith

theorem actualRowPointwiseCluster [DecidableEq I]
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)
    (δ:ℝ)(hδ:0≤δ)(hsmall:3*δ<1)(hW:∀i j o,chord (W i j o)≤δ):
    ∃x0:I,∀i:I,chord (h i*(h x0)⁻¹)≤6*δ:=by
  obtain ⟨x0,hroot⟩:=actualClusterRoot h δ (actualGlobalPairBound W w hw hs δ hδ hW h hmin)
  have hmean:=actualClusterMean h x0 δ hδ hroot
  refine ⟨x0,?_⟩
  intro i
  have hnear:‖rowMean W w h i-qvec (h x0)‖≤3*δ:=by
    have he:rowMean W w h i-qvec (h x0)=
      (rowMean W w h i-siteMean h)+(siteMean h-qvec (h x0)):=by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith [rowMeanNear W w hw hs h i δ hδ hW,hmean])
  have hn:=rowMeanNonzero W w h i x0 δ hsmall hnear
  let X:=rowTarget W h i
  let ω:=rowWeight (I:=I) w
  let A:=actualAvg X ω
  have hnA:A≠0:=hn
  let q:=normalizedGroup A hnA
  have hminrow:=actualGlobalMinRow W w rev hWrev hwrev hself hw h hmin i q
  have hobj:actualObjective X ω (h i)≤actualObjective X ω q:=by
    dsimp [X,ω]
    rw [rowObjectiveRead,rowObjectiveRead]
    exact mul_le_mul_of_nonneg_left hminrow (by positivity)
  have hun:=actualUniqueMean X ω (rowWeightSum w hs) hnA (h i)
  have he:h i=q:=hun.2 (le_antisymm hobj hun.1)
  rw [←relativeChordEuclidean,he]
  have hnorm:‖qvec q-A‖≤‖qvec (h x0)-A‖:=normalizedNearest A hnA (h x0)
  have hnearA:‖A-qvec (h x0)‖≤3*δ:=hnear
  calc
    _=‖(qvec q-A)+(A-qvec (h x0))‖:=by congr 1;abel
    _≤‖qvec q-A‖+‖A-qvec (h x0)‖:=norm_add_le _ _
    _≤6*δ:=by rw [norm_sub_rev (qvec (h x0)) A] at hnorm;linarith

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.rowWeightSum
#print axioms XuGap.ActualFrameRowMinimizer851.rowObjectiveRead
#print axioms XuGap.ActualFrameRowMinimizer851.rowMeanNear
#print axioms XuGap.ActualFrameRowMinimizer851.actualRowPointwiseCluster
