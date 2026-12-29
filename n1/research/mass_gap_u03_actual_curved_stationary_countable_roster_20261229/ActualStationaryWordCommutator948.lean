import XuGap.ActualStationaryPathForceJets948

/-! True second primitive coefficient contains all ordered commutators.
This identifies the cubic chord-force term, rather than treating
parallel transports as commuting scalar variables. -/
noncomputable section
namespace XuGap.ActualStationaryWordCommutator948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.ActualStationaryPathForceJets948
open NormedSpace

def pairComm : List Mat→Mat
  | []=>0
  | a::p=>a*p.sum-p.sum*a+pairComm p

theorem second_zero_comm (p:List Mat) :
    second p 0=p.sum*p.sum+pairComm p := by
  induction p with
  | nil=>simp [second,pairComm]
  | cons a p ih=>
    simp only [second,zero_smul,exp_zero,one_mul,word_zero,mul_one,first_zero,ih,List.sum_cons,pairComm]
    noncomm_ring

theorem coeff_two (p:List Mat) :
    (1/2:ℝ) • second p 0 =
      (1/2:ℝ) • (p.sum*p.sum)+(1/2:ℝ) • pairComm p := by
  rw [second_zero_comm,smul_add]

end XuGap.ActualStationaryWordCommutator948
end
#print axioms XuGap.ActualStationaryWordCommutator948.second_zero_comm
#print axioms XuGap.ActualStationaryWordCommutator948.coeff_two
