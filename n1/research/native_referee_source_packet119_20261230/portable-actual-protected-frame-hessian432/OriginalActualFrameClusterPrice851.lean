import OriginalActualFrameRowMinimizer851
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Actual global rooted frame pair minimizer supplies a quaternion
cluster. First the averaged squared pair bound uses the true compact
chord triangle; then one true site has its full row close. This is
not yet a pointwise sup conclusion from an average alone. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][Fintype J]

omit [Fintype I] [Nonempty I] [Fintype J] in theorem pairChordBound (W:I→I→J→SU2)(h:I→SU2)(i j:I)(o:J):
    chord (h i*(h j)⁻¹)≤chord (h i*W i j o*(h j)⁻¹)+chord (W i j o):=by
  have hprod:h i*(h j)⁻¹=(h i*W i j o*(h j)⁻¹)*(h j*(W i j o)⁻¹*(h j)⁻¹):=by group
  calc
    _≤chord (h i*W i j o*(h j)⁻¹)+chord (h j*(W i j o)⁻¹*(h j)⁻¹):=by
      conv_lhs=>rw [hprod]
      exact nativeChordMul _ _
    _=_:=by rw [chordConj,chordInv]

omit [Fintype I] [Nonempty I] in theorem pairSquaredBound (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (h:I→SU2)(δ:ℝ)(hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ)(i j:I):
    chord (h i*(h j)⁻¹)^2≤2*pairCost W w h i j+2*δ^2:=by
  have h0:0≤chord (h i*(h j)⁻¹):=Real.sqrt_nonneg _
  have hpoint:∀o:J,chord (h i*(h j)⁻¹)^2≤2*chord (h i*W i j o*(h j)⁻¹)^2+2*δ^2:=by
    intro o
    have hb:= (pairChordBound W h i j o).trans (add_le_add (le_refl _) (hW i j o))
    have hp:0≤chord (h i*W i j o*(h j)⁻¹):=Real.sqrt_nonneg _
    have hh:chord (h i*(h j)⁻¹)^2≤(chord (h i*W i j o*(h j)⁻¹)+δ)^2:=
      (sq_le_sq₀ h0 (add_nonneg hp hδ)).mpr hb
    nlinarith [sq_nonneg (chord (h i*W i j o*(h j)⁻¹)-δ)]
  calc
    _=∑ o:J,w o*chord (h i*(h j)⁻¹)^2:=by rw [←Finset.sum_mul,hs,one_mul]
    _≤∑ o:J,w o*(2*chord (h i*W i j o*(h j)⁻¹)^2+2*δ^2):=
      Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (hpoint o) (hw o))
    _=_:=by
      unfold pairCost
      simp_rw [mul_add,Finset.sum_add_distrib]
      rw [←Finset.sum_mul,hs,one_mul,Finset.mul_sum]
      apply congrArg (fun x:ℝ=>x+2*δ^2)
      apply Finset.sum_congr rfl;intro o _;ring

omit [Nonempty I] in theorem flatTrialCost (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (δ:ℝ)(hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ):
    totalCost W w (fun _=>1)≤(Fintype.card I:ℝ)^2*δ^2:=by
  unfold totalCost pairCost
  simp only [one_mul,inv_one,mul_one]
  calc
    _≤∑i:I,∑j:I,∑o:J,w o*δ^2:=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      apply Finset.sum_le_sum;intro o _
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) hδ).mpr (hW i j o)) (hw o)
    _=_:=by
      have hinner:(∑o:J,w o*δ^2)=δ^2:=by rw [←Finset.sum_mul,hs,one_mul]
      simp_rw [hinner]
      simp [nsmul_eq_mul]
      ring

omit [Nonempty I] in theorem actualGlobalPairBound (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (δ:ℝ)(hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g):
    (∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)^2*δ^2:=by
  have hc:totalCost W w h≤(Fintype.card I:ℝ)^2*δ^2:=(hmin _).trans (flatTrialCost W w hw hs δ hδ hW)
  calc
    _≤∑i:I,∑j:I,(2*pairCost W w h i j+2*δ^2):=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      exact pairSquaredBound W w hw hs h δ hδ hW i j
    _=2*totalCost W w h+2*(Fintype.card I:ℝ)^2*δ^2:=by
      unfold totalCost
      simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      rw [Fintype.card]
      ring
    _≤_:=by linarith

theorem actualClusterRoot (h:I→SU2)(δ:ℝ)
    (hb:(∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)^2*δ^2):
    ∃ x0:I, (∑j:I,chord (h x0*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)*δ^2:=by
  by_contra! hn
  have hs:(∑i:I,4*(Fintype.card I:ℝ)*δ^2)<∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2:=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hn i)
  have he:(∑i:I,4*(Fintype.card I:ℝ)*δ^2)=4*(Fintype.card I:ℝ)^2*δ^2:=by
    rw [Finset.sum_const,nsmul_eq_mul,Fintype.card]
    ring
  rw [he] at hs
  linarith

def siteMean (h:I→SU2):QSpace:=actualAvg h (fun _=>(Fintype.card I:ℝ)⁻¹)

theorem actualClusterMean (h:I→SU2)(x0:I)(δ:ℝ)(hδ:0≤δ)
    (hb:(∑j:I,chord (h x0*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)*δ^2):
    ‖siteMean h-qvec (h x0)‖≤2*δ:=by
  let p:ℝ:=Fintype.card I
  have hp:0<p:=by dsimp [p];exact_mod_cast Fintype.card_pos
  have hsum:(∑i:I,p⁻¹)=1:=by rw [Finset.sum_const,nsmul_eq_mul];exact mul_inv_cancel₀ hp.ne'
  have he:siteMean h-qvec (h x0)=∑i:I,p⁻¹ • (qvec (h i)-qvec (h x0)):=by
    unfold siteMean actualAvg
    change (∑ i:I,p⁻¹ • qvec (h i))-qvec (h x0)=_
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hsum,one_smul]
  rw [he]
  have hdist:∀i:I,‖qvec (h i)-qvec (h x0)‖=chord (h x0*(h i)⁻¹):=by
    intro i
    rw [relativeChordEuclidean]
    have hh:(h i*(h x0)⁻¹)⁻¹=h x0*(h i)⁻¹:=by group
    rw [←hh,chordInv]
  have hCS:(∑i:I,chord (h x0*(h i)⁻¹))^2≤p*∑i:I,chord (h x0*(h i)⁻¹)^2:=by
    simpa [p] using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i:I=>chord (h x0*(h i)⁻¹)))
  have hs1:0≤∑i:I,chord (h x0*(h i)⁻¹):=Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
  have hb':(∑i:I,chord (h x0*(h i)⁻¹))^2≤(2*p*δ)^2:=by
    calc
      _≤p*∑i:I,chord (h x0*(h i)⁻¹)^2:=hCS
      _≤p*(4*p*δ^2):=mul_le_mul_of_nonneg_left hb hp.le
      _=_:=by ring
  have hs2:∑i:I,chord (h x0*(h i)⁻¹)≤2*p*δ:=(sq_le_sq₀ hs1 (by positivity)).mp hb'
  calc
    _≤∑i:I,‖p⁻¹ • (qvec (h i)-qvec (h x0))‖:=norm_sum_le _ _
    _=p⁻¹*∑i:I,chord (h x0*(h i)⁻¹):=by
      simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),hdist]
      rw [Finset.mul_sum]
    _≤p⁻¹*(2*p*δ):=mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr hp.le)
    _=_:=by field_simp

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.pairSquaredBound
#print axioms XuGap.ActualFrameRowMinimizer851.actualGlobalPairBound
#print axioms XuGap.ActualFrameRowMinimizer851.actualClusterRoot
#print axioms XuGap.ActualFrameRowMinimizer851.actualClusterMean
