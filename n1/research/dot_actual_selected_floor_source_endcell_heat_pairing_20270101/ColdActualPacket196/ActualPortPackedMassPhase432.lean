import ActualPortPackedPairPhase432
/-! Exact source Words(4) quadratic mass sign under the common packed
phase.  The original ordered coefficient sum is unchanged. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
def actualPortPackedMassB432(s:Finset n)(J C:Op n):FC n:=
  -(1/2:ℂ) • ∑i,∑j,C i j •
    (actualPortPackedX432 s J i*actualPortPackedX432 s J j)
theorem actualPortPackedMassPhase432(s:Finset n)(J C:Op n):
    twist (quantU (actualPortPackedPhase432 (n:=n))) (actualPortPackedMassB432 s (-J) C)=
      (1/2:ℂ) • ∑i,∑j,C i j •
        (actualPortPackedX432 s J i*actualPortPackedX432 s J j):=by
  unfold actualPortPackedMassB432
  simp only [twist_scalar,map_sum,map_mul,actualPortPackedPhaseX432,smul_mul_smul_comm]
  have hi:(-Complex.I)*(-Complex.I)=(-1:ℂ):=by rw [neg_mul_neg,Complex.I_mul_I]
  simp only [hi,neg_one_smul,smul_neg,Finset.sum_neg_distrib,smul_neg,neg_smul,neg_neg,one_smul]
end
end Paper
#print axioms Paper.actualPortPackedMassPhase432
