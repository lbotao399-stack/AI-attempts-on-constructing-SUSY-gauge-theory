import XuGap.ActualNativePhysicalSignMatrix
import XuGap.ActualNativeSpectralProjection
import XuGap.ActualMagneticGraphBound
namespace XuGap.ActualNativePositiveBandBound
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignSize XuGap.ActualNativePhysicalSignWeightedDefect
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeQColor
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphBound

theorem identity_rowBound (n:ℕ) [NeZero n]:
    rowBound (fullWeight n) (1:Matrix (FullIndex n) (FullIndex n) ℂ) 1:=by
  intro i
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply,fullWeight,torusWeight_diagonal]
  · intro j hj h
    simp [Matrix.one_apply,Ne.symm h]
  · simp

theorem scale_rowBound {n:ℕ} [NeZero n] (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (a:ℝ) (c:ℂ) (h:rowBound (fullWeight n) A a):
    rowBound (fullWeight n) (c • A) (‖c‖*a):=by
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul]
  calc
    _=‖c‖*∑ j,fullWeight n i j*‖A i j‖:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring
    _≤_:=mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem positiveBand_rowCol (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hconcat:∀ (x:Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2)
    (hq:96*δ*nativeMoment 2*nativeMoment 0<1):
    let S:=actualSignMatrix n k U
    let hS:=actualSignMatrix_hermitian n k U hU hstar
    let H:=positiveProjection S hS
    let q:=96*δ*nativeMoment 2*nativeMoment 0
    let a:=(1+12*nativeMoment 0*(1+q/(1-q)))/2
    rowBound (fullWeight n) H a ∧ colBound (fullWeight n) H a ∧
    rowBound (fullWeight n) (1-H) (1+a) ∧ colBound (fullWeight n) (1-H) (1+a):=by
  let S:=actualSignMatrix n k U
  let hS:=actualSignMatrix_hermitian n k U hU hstar
  let T:=spectralSign S hS
  let H:=positiveProjection S hS
  let q:=96*δ*nativeMoment 2*nativeMoment 0
  let A:=12*nativeMoment 0
  let a:=(1+A*(1+q/(1-q)))/2
  have hW (i j:FullIndex n):0≤fullWeight n i j:=(zero_le_one.trans (torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1))
  have hsym (i j:FullIndex n):fullWeight n i j=fullWeight n j i:=torusWeight_symm n nativeRate i.1 j.1
  have hSrow:rowBound (fullWeight n) S A:=flatten_row _ _ (physicalSignKernel_row n k U hU)
  have hD:=actualSignMatrix_spectral_error n k U δ hδ hU hconcat hstar hq
  have hDr:rowBound (fullWeight n) (T-S) (A*(q/(1-q))):=hD.1
  have hT:rowBound (fullWeight n) T (A+A*(q/(1-q))):=by
    have h:=row_add (fullWeight n) hW S (T-S) _ _ hSrow hDr
    rw [show S+(T-S)=T by abel] at h
    exact h
  have hH:rowBound (fullWeight n) H a:=by
    have h:=scale_rowBound (1+T) _ (1/2:ℂ) (row_add (fullWeight n) hW 1 T _ _ (identity_rowBound n) hT)
    change rowBound (fullWeight n) H _ at h
    have he:‖(1/2:ℂ)‖*(1+(A+A*(q/(1-q))))=a:=by
      norm_num
      dsimp [a]
      ring
    rwa [he] at h
  have hHstar:Hᴴ=H:=positiveProjection_star S hS
  have hneg:rowBound (fullWeight n) (-H) a:=by
    intro i
    simpa only [Matrix.neg_apply,norm_neg] using hH i
  have hc:rowBound (fullWeight n) (1-H) (1+a):=by
    simpa only [sub_eq_add_neg] using row_add (fullWeight n) hW 1 (-H) 1 a (identity_rowBound n) hneg
  have hcstar:(1-H)ᴴ=1-H:=by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hHstar]
  exact ⟨hH,hermitian_col _ hsym _ hHstar _ hH,hc,hermitian_col _ hsym _ hcstar _ hc⟩

theorem rowBound_lower_rate (n:ℕ) [NeZero n] (c:ℝ) (hc:c≤nativeRate)
    (A:Matrix (FullIndex n) (FullIndex n) ℂ) (a:ℝ)
    (h:rowBound (fullWeight n) A a):
    rowBound (fun i j=>torusWeight n c i.1 j.1) A a:=by
  intro i
  exact (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (by
    unfold fullWeight torusWeight
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg (A i j)))).trans (h i)

theorem colBound_lower_rate (n:ℕ) [NeZero n] (c:ℝ) (hc:c≤nativeRate)
    (A:Matrix (FullIndex n) (FullIndex n) ℂ) (a:ℝ)
    (h:colBound (fullWeight n) A a):
    colBound (fun i j=>torusWeight n c i.1 j.1) A a:=by
  intro j
  exact (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (by
    unfold fullWeight torusWeight
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg (A i j)))).trans (h j)

end
end XuGap.ActualNativePositiveBandBound
#print axioms XuGap.ActualNativePositiveBandBound.identity_rowBound
#print axioms XuGap.ActualNativePositiveBandBound.scale_rowBound
#print axioms XuGap.ActualNativePositiveBandBound.positiveBand_rowCol
#print axioms XuGap.ActualNativePositiveBandBound.rowBound_lower_rate
#print axioms XuGap.ActualNativePositiveBandBound.colBound_lower_rate
