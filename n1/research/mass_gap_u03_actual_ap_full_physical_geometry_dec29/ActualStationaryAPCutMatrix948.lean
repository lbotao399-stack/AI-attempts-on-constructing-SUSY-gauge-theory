import XuGap.ActualStationaryAPOriginalSite948
import XuGap.ActualStationaryReflectedPullSeries948

/-! The actual absolute AP reflected coordinate cut is a diagonal
real unitary, not an AP-to-periodic unitary. Exact algebra and all
entry norm bounds on the SAME physical AP operator. -/
noncomputable section
namespace XuGap.ActualStationaryAPCutMatrix948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign
variable {n:ℕ} [NeZero n]

def cutMatrix (ap:Fin 4→Bool) (A:Op n):Op n:=fun i j=>
  originalCut ap i.1*A i j*originalCut ap j.1

theorem cut_norm (ap:Fin 4→Bool) (A:Op n) (i j:Slot n):
    ‖cutMatrix ap A i j‖=‖A i j‖:=by simp [cutMatrix,norm_mul,original_cut_norm]

theorem cut_mul (ap:Fin 4→Bool) (A B:Op n):
    cutMatrix ap (A*B)=cutMatrix ap A*cutMatrix ap B:=by
  ext i j
  unfold cutMatrix
  simp only [Matrix.mul_apply]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  have ht:=original_cut_sq ap t.1
  calc
    _ = originalCut ap i.1*(A i t*B t j)*originalCut ap j.1*(originalCut ap t.1*originalCut ap t.1) := by rw [ht,mul_one]
    _ = _ := by ring

theorem cut_one (ap:Fin 4→Bool):cutMatrix ap (1:Op n)=1:=by
  ext i j
  by_cases h:i=j
  · subst j
    simp [cutMatrix,original_cut_sq,Matrix.one_apply]
  · simp [cutMatrix,Matrix.one_apply,h]

theorem cut_sub (ap:Fin 4→Bool) (A B:Op n):
    cutMatrix ap (A-B)=cutMatrix ap A-cutMatrix ap B:=by
  ext i j
  simp [cutMatrix,Matrix.sub_apply]
  ring

theorem cut_add (ap:Fin 4→Bool) (A B:Op n):
    cutMatrix ap (A+B)=cutMatrix ap A+cutMatrix ap B:=by
  ext i j
  simp [cutMatrix,Matrix.add_apply]
  ring

theorem cut_neg (ap:Fin 4→Bool) (A:Op n):
    cutMatrix ap (-A)=-cutMatrix ap A:=by
  ext i j
  simp [cutMatrix,Matrix.neg_apply]

theorem cut_smul (ap:Fin 4→Bool) (A:Op n) (c:ℂ):
    cutMatrix ap (c • A)=c • cutMatrix ap A:=by
  ext i j
  simp [cutMatrix,Matrix.smul_apply,smul_eq_mul]
  ring

theorem cut_star (ap:Fin 4→Bool) (A:Op n):
    cutMatrix ap Aᴴ=(cutMatrix ap A)ᴴ:=by
  ext i j
  simp only [cutMatrix,Matrix.conjTranspose_apply,StarMul.star_mul,original_cut_real]
  ring

theorem cut_involutive (ap:Fin 4→Bool) (A:Op n):
    cutMatrix ap (cutMatrix ap A)=A:=by
  ext i j
  unfold cutMatrix
  calc
    _ = (originalCut ap i.1*originalCut ap i.1)*A i j*(originalCut ap j.1*originalCut ap j.1) := by ring
    _ = _ := by rw [original_cut_sq,original_cut_sq,one_mul,mul_one]

theorem cut_pow (ap:Fin 4→Bool) (A:Op n) (k:ℕ):
    cutMatrix ap (A^k)=(cutMatrix ap A)^k:=by
  induction k with
  | zero=>simpa using cut_one (n:=n) ap
  | succ k ih=>rw [pow_succ,pow_succ,cut_mul,ih]

theorem cut_weightedSignTail (ap:Fin 4→Bool) (E:Op n):
    cutMatrix ap (weightedSignTail E)=weightedSignTail (cutMatrix ap E):=by
  ext i j
  unfold weightedSignTail
  change originalCut ap i.1*(∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) i j)*originalCut ap j.1=_
  rw [←tsum_mul_left,←tsum_mul_right]
  congr 1
  funext k
  rw [←cut_pow]
  simp [cutMatrix]
  ring

end XuGap.ActualStationaryAPCutMatrix948
end
#print axioms XuGap.ActualStationaryAPCutMatrix948.cut_norm
#print axioms XuGap.ActualStationaryAPCutMatrix948.cut_mul
#print axioms XuGap.ActualStationaryAPCutMatrix948.cut_one
#print axioms XuGap.ActualStationaryAPCutMatrix948.cut_star
#print axioms XuGap.ActualStationaryAPCutMatrix948.cut_involutive
#print axioms XuGap.ActualStationaryAPCutMatrix948.cut_weightedSignTail
