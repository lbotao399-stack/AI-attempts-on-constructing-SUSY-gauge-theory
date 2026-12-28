import TrialDelay

/-!
# First variation on the two opposite constant columns
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.MagneticSpin947 (gamma)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticDiracAnticommutator947 (D)
open XuGap.MagneticNegativeFlux947 (negativeD)
open XuGap.NativeGridStep947 (nativeSample)
open XuGap.NativeGridCells947 (corner)
open XuGap.NativeGridChargedGram947
variable {n : ℕ}

open XuGap.NativeMagneticNeutralLift947 (perturbPhi perturbPhi_ground perturbColor neutralColor)
open XuGap.ActualFiniteSU2OverlapU01 (Op)

def shiftedColor (z : ℂ) (v : Spin) :=
  tint upper (z • v) - tint lowerColor (conj z • v)

theorem neutral_commutator (ε : ℝ) (x : Vec) (i : Fin 4) :
    velocity ε x i * basisMat neutral - basisMat neutral * velocity ε x i =
      (Complex.I * (Real.sqrt 2:ℂ) * ε * (e i 0:ℂ)) •
        (perturbPhi (reflected x) • basisMat upper -
          conj (perturbPhi (reflected x)) • basisMat lowerColor) := by
  have a : basisMat neutral = !![Complex.I,0;0,-Complex.I] := by
    simp [basisMat,neutral,Pi.single_apply]
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [a,velocity_connection,upper,lowerColor,basisMat,basisMat,color_basis,color_basis]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,neutralColor,perturbColor] <;>
    ring_nf <;> simp [Complex.I_sq,hs]

theorem neutral_derivative (ε : ℝ) (v : Spin) (i : Fin 4) (x : Vec) :
    covariant ε (neutralColumn v) i x =
      (Complex.I * (Real.sqrt 2:ℂ) * ε * (e i 0:ℂ)) • shiftedColor (perturbPhi (reflected x)) v := by
  apply color_ext
  intro j
  have a : fderiv ℝ (neutralColumn v) x = 0 := by
    change fderiv ℝ (fun _ : Vec => tint neutral v) x = 0
    simp
  have z : colorField 0 j = 0 := map_zero (colorEmbedding j)
  have h (c : ℂ) (u w : Fiber) :
      colorField (c • (u-w)) j = c • (colorField u j - colorField w j) := by
    simp [colorField,smul_sub,mul_sub,sub_smul,Finset.smul_sum,Finset.sum_sub_distrib,smul_smul]
  rw [covariant_matrix ε (neutral_smooth v),a,ContinuousLinearMap.zero_apply,z,zero_add,
    neutralColumn,colored,tint_matrix,mul_smul_comm,smul_mul_assoc,←smul_sub,
    neutral_commutator,shiftedColor,h,tint_matrix,tint_matrix,map_smul,map_smul,
    PiLp.smul_apply,PiLp.smul_apply,smul_comm (toSpin v j),smul_sub,
    smul_comm (toSpin v j),smul_comm (toSpin v j),smul_smul,smul_smul,smul_eq_mul,smul_eq_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.neutral_commutator
#print axioms XuGap.MagneticGrid.neutral_derivative
