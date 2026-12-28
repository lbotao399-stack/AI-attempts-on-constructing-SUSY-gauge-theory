import XuGap.ActualSeminormRegular
import XuGap.SpinOnBand
import XuGap.ActualOriginalNativeBlocks
noncomputable section
open Real
open scoped InnerProductSpace
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
def actualSliceCore (j:ℕ) : H→ₗ[ℂ] S.resolution.smooth:=
  (S.resolution.band j).toLinearMap.codRestrict _ (S.resolution.band_smooth j)
theorem actualSliceCore_commSpin (z:ℂ) (j:ℕ) (v:S.resolution.smooth):
    actualSliceCore (S:=S) j (X.fields.susy.spin z v)=X.fields.susy.spin z (actualSliceCore (S:=S) j v):=by
  cases j with
  | zero=>
    have he:0<(1:ℝ):=by norm_num
    have h (w:H):actualSliceCore (S:=S) 0 w=X.energy.core he.le w:=by
      apply Subtype.ext
      change S.read (sliceSymbol 0) w=S.cut 1 w
      rw [slice_zero];rfl
    rw [h,h,X.fields.susy.spin_core z X.energy he]
  | succ j=>
    let k:=j+1
    have hsym:sliceSymbol k=fun p=>energySymbol ((k:ℝ)+1) p-energySymbol k p:=by
      funext p
      have hk:k≠0:=Nat.succ_ne_zero j
      by_cases hp:p.1≤k
      · have h:p.1≤(k:ℝ)+1:=by linarith
        simp [energySymbol,sliceSymbol,hp,h,hk,not_lt_of_ge hp]
      · simp [energySymbol,sliceSymbol,hp,hk,lt_of_not_ge hp]
    have h1:0<(k:ℝ)+1:=by positivity
    have h2:0<(k:ℝ):=by unfold k;positivity
    have h (w:H):actualSliceCore (S:=S) k w=X.energy.core h1.le w-X.energy.core h2.le w:=by
      apply Subtype.ext
      change S.read (sliceSymbol k) w=S.cut ((k:ℝ)+1) w-S.cut k w
      rw [hsym,S.sub (energySymbol_bounded _) (energySymbol_bounded _)];rfl
    change actualSliceCore (S:=S) k (X.fields.susy.spin z v)=X.fields.susy.spin z (actualSliceCore (S:=S) k v)
    rw [h,h,map_sub,X.fields.susy.spin_core z X.energy h1,X.fields.susy.spin_core z X.energy h2]
theorem actualSliceCore_fixedUpper (j:ℕ) (v:H):
    X.energy.core (E:=(j:ℝ)+1) (by positivity) (actualSliceCore (S:=S) j v)=actualSliceCore (S:=S) j v:=by
  apply Subtype.ext
  change S.cut ((j:ℝ)+1) (S.read (sliceSymbol j) v)=S.read (sliceSymbol j) v
  rw [←ContinuousLinearMap.mul_apply]
  change (S.read (energySymbol ((j:ℝ)+1))*S.read (sliceSymbol j)) v=_
  rw [←S.mul (energySymbol_bounded _) (slice_bounded _)]
  congr 2
  funext p
  by_cases hp:p.1≤(j:ℝ)+1
  · simp [energySymbol,hp]
  · simp [sliceSymbol,hp]
theorem actualOriginalSpin_semiregular (z:ℂ):
    ActualSeminormRegular S (X.fields.susy.spin z):=by
  intro m
  refine ⟨m+1,spinCost z,spinCost_nonneg _,fun v=>?_⟩
  apply S.resolution.pieces.least
  intro j
  have he:0<(j:ℝ)+1:=by positivity
  have hb:=X.fields.susy.scaled_band z X.energy he (by norm_num:0<(1:ℝ)) (actualSliceCore (S:=S) j v:H)
  rw [actualSliceCore_fixedUpper X j v] at hb
  simp only [Real.sqrt_one,Complex.ofReal_one,one_smul,one_mul] at hb
  change (1+(j:ℝ))^m*‖(actualSliceCore (S:=S) j (X.fields.susy.spin z v):H)‖≤_
  rw [actualSliceCore_commSpin X]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have h:√((j:ℝ)+1)≤1+j:=by
    have h0:0≤√((j:ℝ)+1):=Real.sqrt_nonneg _
    have hs:=Real.sq_sqrt (show 0≤(j:ℝ)+1 by positivity)
    nlinarith [sq_nonneg (√((j:ℝ)+1)-((j:ℝ)+1))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (spinCost_nonneg z)) (norm_nonneg _)) (by positivity)).trans ?_
  have hh:=mul_le_mul_of_nonneg_left (S.resolution.pieces.dom (m+1) j v) (spinCost_nonneg z)
  rw [pow_succ] at hh
  change spinCost z*((1+(j:ℝ))^m*(1+(j:ℝ))*‖(actualSliceCore (S:=S) j v:H)‖)≤_ at hh
  convert hh using 1;ring
#print axioms XuGap.actualSliceCore_commSpin
#print axioms XuGap.actualSliceCore_fixedUpper
#print axioms XuGap.actualOriginalSpin_semiregular
end XuGap
