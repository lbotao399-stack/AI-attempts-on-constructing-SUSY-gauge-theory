import OriginalActualFrameSupCluster851
import ActualOldNativeRawSelectedPredictorMeanL1432

/-! Original all-real frame Lemma10.1 global minimizer L1
cluster: actual complete ordered pair objective, not weak
sup pair condition. Average chord rather than maximum.
Source-only. -/
noncomputable section
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualNativeQuaternionChord851
  ActualPredictorTrueMean851
open scoped BigOperators
variable {I J:Type}[Fintype I][Nonempty I][Fintype J]

def actualOldPairChordTotal432(W:I→I→J→SU2)(w:J→ℝ):ℝ:=
  ∑i,∑j,∑o,w o*chord (W i j o)

def actualOldPairChordRow432(W:I→I→J→SU2)(w:J→ℝ)(i:I):ℝ:=
  (Fintype.card I:ℝ)⁻¹*∑j,∑o,w o*chord (W i j o)

theorem actualOldFramePairL1Bound432(W:I→I→J→SU2)(w:J→ℝ)
    (hw:∀o,0≤w o)(hs:∑o,w o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g):
    ∑i,∑j,chord (h i*(h j)⁻¹)^2≤8*actualOldPairChordTotal432 W w:=by
  have hc:∀u:SU2,chord u^2≤2*chord u:=by
    intro u
    have hb:=Step17Source.Occupied.Marked.actualOldNativeCompactChordLeTwo432 u
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0≤chord u from Real.sqrt_nonneg _)]
  have htrial:totalCost W w (fun _=>1)≤2*actualOldPairChordTotal432 W w:=by
    unfold totalCost pairCost actualOldPairChordTotal432
    simp only [one_mul,inv_one,mul_one,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Finset.sum_le_sum
      (fun o _=>by nlinarith [mul_le_mul_of_nonneg_left (hc (W i j o)) (hw o)])))
  have hcost:= (hmin _).trans htrial
  have hpoint:∀i j o,chord (h i*(h j)⁻¹)^2≤
      2*chord (h i*W i j o*(h j)⁻¹)^2+4*chord (W i j o):=by
    intro i j o
    have hb:=pairChordBound W h i j o
    have hsq:chord (h i*(h j)⁻¹)^2≤
        (chord (h i*W i j o*(h j)⁻¹)+chord (W i j o))^2:=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hb
    nlinarith [sq_nonneg (chord (h i*W i j o*(h j)⁻¹)-chord (W i j o)),hc (W i j o)]
  calc
    _=∑i:I,∑j:I,∑o:J,w o*chord (h i*(h j)⁻¹)^2:=by simp only [←Finset.sum_mul,hs,one_mul]
    _≤∑i:I,∑j:I,∑o:J,w o*(2*chord (h i*W i j o*(h j)⁻¹)^2+4*chord (W i j o)):=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Finset.sum_le_sum
        (fun o _=>mul_le_mul_of_nonneg_left (hpoint i j o) (hw o))))
    _=2*totalCost W w h+4*actualOldPairChordTotal432 W w:=by
      unfold totalCost pairCost actualOldPairChordTotal432
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      ring
    _≤_:=by linarith

theorem actualOldFrameRowMeanL1Near432(W:I→I→J→SU2)(w:J→ℝ)
    (hw:∀o,0≤w o)(hs:∑o,w o=1)(h:I→SU2)(i:I):
    ‖rowMean W w h i-siteMean h‖≤actualOldPairChordRow432 W w i:=by
  have hsite:siteMean h=∑z:I×J,rowWeight w z • qvec (h z.1):=by
    unfold siteMean actualAvg rowWeight
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp [←Finset.sum_smul,←Finset.mul_sum,hs]
  rw [hsite]
  unfold rowMean actualAvg
  rw [←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  calc
    _≤∑z:I×J,‖rowWeight w z • (qvec (rowTarget W h i z)-qvec (h z.1))‖:=norm_sum_le _ _
    _=actualOldPairChordRow432 W w i:=by
      unfold actualOldPairChordRow432
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [norm_smul,Real.norm_eq_abs]; unfold rowWeight; rw [abs_of_nonneg (mul_nonneg (by positivity) (hw o)),
        relativeChordEuclidean]
      unfold rowTarget
      rw [XuGap.ActualRepairPathCompatibility851.chordConj,XuGap.ActualRepairPathCompatibility851.chordInv]
      ring

end XuGap.ActualFrameRowMinimizer851

