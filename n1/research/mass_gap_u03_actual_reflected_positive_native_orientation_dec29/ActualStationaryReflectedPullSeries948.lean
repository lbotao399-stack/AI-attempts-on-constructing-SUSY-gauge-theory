import NativeConjugate
import XuGap.ActualStationaryNativeProjectorSource948

/-! Literal NativeSlots.pullMatrix is unitary algebra relabeling,
also commutes with the actual entrywise binomial series. No
spectral ambiguity or independent physical sign choice. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedPullSeries948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign
variable {n:ℕ} [NeZero n]

theorem pull_one' : pullMatrix (1:Matrix (FullIndex n) (FullIndex n) ℂ)=1 := by
  ext i j
  by_cases h:i=j
  · subst j
    unfold pullMatrix
    rw [Matrix.one_apply_eq,Matrix.one_apply_eq,mul_one]
    simpa [mul_comm] using phase_star i.2.1
  · have hn:nativeSlot n i≠nativeSlot n j:=fun e=>h ((nativeSlot n).injective e)
    simp [pullMatrix,Matrix.one_apply,h,hn]

theorem pull_smul' (c:ℂ) (A:Matrix (FullIndex n) (FullIndex n) ℂ):
    pullMatrix (c•A)=c•pullMatrix A := by
  ext i j
  simp [pullMatrix,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pull_sub' (A B:Matrix (FullIndex n) (FullIndex n) ℂ):
    pullMatrix (A-B)=pullMatrix A-pullMatrix B:=by
  ext i j
  simp [pullMatrix,Matrix.sub_apply]
  ring

theorem pull_neg' (A:Matrix (FullIndex n) (FullIndex n) ℂ):
    pullMatrix (-A)= -pullMatrix A:=by rw [←zero_sub,pull_sub',pull_zero,zero_sub]

theorem pull_pow' (A:Matrix (FullIndex n) (FullIndex n) ℂ) (k:ℕ):
    pullMatrix (A^k)=(pullMatrix A)^k:=by
  induction k with
  | zero => simpa using (pull_one' (n:=n))
  | succ k ih => rw [pow_succ,pow_succ,pull_mul,ih]

theorem pull_weightedSignTail (E:Matrix (FullIndex n) (FullIndex n) ℂ):
    pullMatrix (weightedSignTail E)=weightedSignTail (pullMatrix E):=by
  ext i j
  unfold weightedSignTail
  change spinPhase i.2.1*(∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) (nativeSlot n i) (nativeSlot n j)) *
      star (spinPhase j.2.1)=_
  rw [←tsum_mul_left,←tsum_mul_right]
  congr 1
  funext k
  rw [←pull_pow']
  simp [pullMatrix]
  ring

theorem pull_unweighted_row (A:Matrix (FullIndex n) (FullIndex n) ℂ) (i:Slot n):
    ∑ j,‖pullMatrix A i j‖=∑ j,‖A (nativeSlot n i) j‖ := by
  simp_rw [pull_norm]
  exact Equiv.sum_comp (nativeSlot n) (fun j=>‖A (nativeSlot n i) j‖)

end XuGap.ActualStationaryReflectedPullSeries948
end
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_one'
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_smul'
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_sub'
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_neg'
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_pow'
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_weightedSignTail
#print axioms XuGap.ActualStationaryReflectedPullSeries948.pull_unweighted_row
