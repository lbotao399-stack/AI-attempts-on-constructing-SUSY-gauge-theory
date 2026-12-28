import NeutralDerivative

/-!
# Both signed magnetic readings at a grid vertex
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

theorem neutral_slash (ε : ℝ) (v : Spin) (x : Vec) (j : Fin 3) :
    physicalSlash j (fun i => covariant ε (neutralColumn v) i x) =
      (Complex.I * (Real.sqrt 2:ℂ) * ε) • shiftedColor (perturbPhi (reflected x)) (gamma 0 v) j := by
  rw [physicalSlash, Fin.sum_univ_four]
  simp only [neutral_derivative,e,Pi.single_apply,Fin.isValue,↓reduceIte,
    show (0:Fin 4) ≠ 1 by decide,show (0:Fin 4) ≠ 2 by decide,show (0:Fin 4) ≠ 3 by decide,
    Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,zero_smul,PiLp.zero_apply,
    map_zero,mulVec_zero,add_zero,PiLp.smul_apply,shiftedColor,PiLp.sub_apply,map_smul,
    map_sub,mulVec_smul,mulVec_sub]
  have q (a : Fin 3 → ℂ) :
      asSite.symm ((gammaSpin 0) *ᵥ asSite (tint a v j)) = tint a (gamma 0 v) j := by
    rw [tint_eval a (gamma 0 v)]
    exact colored_axis a v 0 j
  rw [q,q]

def readingColumn (i : Fin 2) : Preferred :=
  ![.inr (.inl (0,0)),.inl (0,0)] i

def neutralResponse (i : Fin 2) (x : Vec) : Fiber :=
  shiftedColor (perturbPhi (reflected x)) (gamma 0 (unitSpin (otherAxis i)))

theorem response_vertex (i j : Fin 2) (x : Vec) :
    ⟪preferred (readingColumn i) x,neutralResponse j x⟫_ℂ =
      if i=j then ⟪preferred (readingColumn i) x,preferred (readingColumn i) x⟫_ℂ else 0 := by
  have u : (∑ k, star (upper k)*lowerColor k) = 0 := by
    rw [upper,lowerColor,color_isometry]; simp
  have d : (∑ k, star (lowerColor k)*upper k) = 0 := by
    rw [lowerColor,upper,color_isometry]; simp
  have a : preferred (readingColumn 0) x =
      tint lowerColor (MagneticSpin947.spinJ (spin0Embed (perturbPhi (reflected x)))) := rfl
  have b : preferred (readingColumn 1) x =
      tint upper (spin0Embed (perturbPhi (reflected x))) := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.mk_one,a,b,neutralResponse,shiftedColor,inner_sub_right,
      tint_inner,u,d,positive_normal,negative_normal,one_mul,zero_mul] <;>
    simp [otherAxis,unitSpin,MagneticSpin947.gamma,MagneticSpin947.g1,MagneticSpin947.spinJ,
      spin0Embed,PiLp.inner_apply,RCLike.inner_apply',Fin.sum_univ_four]

theorem response_grid (i j : Fin 2) :
    ⟪sample n (preferred (readingColumn i)),sample n (neutralResponse j)⟫_ℂ =
    if i=j then ⟪sample n (preferred (readingColumn i)),sample n (preferred (readingColumn i))⟫_ℂ
    else 0 := by
  rw [corner_gram,corner_gram]
  simp_rw [response_vertex]
  by_cases h : i=j <;> simp [h]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.neutral_slash
#print axioms XuGap.MagneticGrid.response_vertex
#print axioms XuGap.MagneticGrid.response_grid
