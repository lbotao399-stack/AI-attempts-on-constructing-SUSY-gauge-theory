import ActualPortAuxBlockSecondIntegral432
import ActualPortGrassmannEvenGaussian432
/-! Exact first-block marked Berezin factorization; the second
Gaussian is even, hence moving it past arbitrary first-block marks
never introduces a sign. No physical determinant nonzero. -/
namespace Paper
open Matrix YM YM.CF
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

theorem actualPortCenteredBlockFirstIntegral432(A B:Op n)(O:actualPortGrass432 n):
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*actualPortAuxFirstAlg432 O)=
      actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432 *
      actualPortBerezinLight432 (actualPortGrassGaussian432 A*O)*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B):=by
  rw [actualPortAuxBlockGaussianProduct432,mul_assoc]
  have hb:Commute (actualPortAuxSecondAlg432 (actualPortGrassGaussian432 B)) (actualPortAuxFirstAlg432 O):=by
    have h:=actualPortGrassGaussianCommute432 (fromBlocks (0:Op n) 0 0 B) (actualPortAuxFirstAlg432 O)
    rw [actualPortAuxBlockGaussianProduct432] at h
    have hz:actualPortGrassGaussian432 (0:Op n)=1:=by
      unfold actualPortGrassGaussian432 actualPortGrassForm432
      simp only [Matrix.zero_apply,zero_smul,Finset.sum_const_zero,smul_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hne; simp [zero_pow hne]
      · simp
    rw [hz,map_one,one_mul] at h
    exact h
  rw [hb.eq,←mul_assoc,←map_mul]
  exact actualPortAuxBzPairFactor432 _ _

end
end Paper
#print axioms Paper.actualPortCenteredBlockFirstIntegral432
