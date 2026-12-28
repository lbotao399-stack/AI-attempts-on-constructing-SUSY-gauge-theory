import XuGap.NativeGridChargedGram947
namespace XuGap.NativeMagneticNeutralLift947
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix
open XuGap.MagneticSpin947 XuGap.MagneticGroundCover947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticPhysicalSeam947
open XuGap.NativeGridCells947 XuGap.NativeGridChargedGram947

/-- One of the actual normalized (1,2) charged product ground
sections. Its off-diagonal real connection perturbation is globally
smooth with the same magnetic transition function. -/
def perturbPhi (x:Position):ℂ :=
  normalizedTheta 1 0 (x 0,x 1)*normalizedTheta 2 0 (x 2,x 3)

theorem perturbPhi_ground (x:Position):
    positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0) x=spin0Embed (perturbPhi x):=rfl

theorem perturbPhi_contDiff_two : ContDiff ℝ 2 perturbPhi:=by
  let P : Spin→L[ℝ]ℂ:=(PiLp.proj (𝕜:=ℂ) 2 (fun _:Fin 4=>ℂ) 0).restrictScalars ℝ
  have h:=P.contDiff.comp (positiveGroundCover_contDiff_two 1 2 (by norm_num) (by norm_num) (0,0))
  have he : P ∘ positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)=perturbPhi:=by
    funext x
    rw [Function.comp_apply,perturbPhi_ground]
    rfl
  rwa [he] at h

theorem perturbPhi_seam (j:Fin 4) (x:Position):
    perturbPhi (x+e j)=phase 1 2 j x*perturbPhi x:=by
  have h:=positiveGroundCover_seam 1 2 (by norm_num) (by norm_num) (0,0) j x
  rw [perturbPhi_ground,perturbPhi_ground] at h
  exact congrArg (fun v:Spin=>v 0) h

theorem perturbPhi_norm_integral :
    (∫ x,star (perturbPhi x)*perturbPhi x∂unitMeasure)=1:=by
  have h:=positive_cube_gram 1 2 (by norm_num) (by norm_num) (0,0) (0,0)
  simp_rw [perturbPhi_ground] at h
  simpa [PiLp.inner_apply,spin0Embed,Fin.sum_univ_four,RCLike.inner_apply',mul_comm] using h

abbrev Mat:=Matrix (Fin 2) (Fin 2) ℂ
def neutralColor : Mat:=!![1,0;0,-1]
def plusColor : Mat:=!![0,1;0,0]
def minusColor : Mat:=!![0,0;1,0]
def perturbColor (z:ℂ):Mat:=!![0,z;star z,0]

theorem perturbColor_hermitian (z:ℂ): (perturbColor z).conjTranspose=perturbColor z:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturbColor,Matrix.conjTranspose_apply]
theorem perturbColor_trace (z:ℂ):Matrix.trace (perturbColor z)=0:=by
  simp [perturbColor,Matrix.trace,Fin.sum_univ_two]
theorem perturbColor_ad_neutral (z:ℂ):
    (-Complex.I) • (perturbColor z*neutralColor-neutralColor*perturbColor z)=
      (2*Complex.I*z) • plusColor+(-2*Complex.I*star z) • minusColor:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturbColor,neutralColor,plusColor,minusColor,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- The two actual opposite-chirality neutral slots, whose
nonzero perturbation block removes the neutral quaternionic line. -/
def neutralMinusSpin (a b:ℂ):Spin:=!₂[0,a,b,0]

def perturbPlus (z a b:ℂ):Spin := (2*Complex.I*z) • gamma 0 (neutralMinusSpin a b)
def perturbMinus (z a b:ℂ):Spin := (-2*Complex.I*star z) • gamma 0 (neutralMinusSpin a b)

theorem perturbPlus_read (z a b:ℂ):
    ⟪spin0Embed z,perturbPlus z a b⟫_ℂ=(2*Complex.I*b)*(star z*z):=by
  simp [perturbPlus,neutralMinusSpin,gamma,g1,spin0Embed,PiLp.inner_apply,RCLike.inner_apply',Fin.sum_univ_four]
  ring

theorem perturbMinus_read (z a b:ℂ):
    ⟪spinJ (spin0Embed z),perturbMinus z a b⟫_ℂ=(2*Complex.I*a)*(star z*z):=by
  simp [perturbMinus,neutralMinusSpin,gamma,g1,spin0Embed,spinJ,PiLp.inner_apply,RCLike.inner_apply',Fin.sum_univ_four]
  ring

/-- Exact matrix of the first perturbation from neutral minus
constants into two charged plus ground rows, in a fixed common
field convention. Both rows nonzero, no adjustable fitted phase. -/
theorem perturbPlus_integrated (a b:ℂ):
    (∫ x,⟪spin0Embed (perturbPhi x),perturbPlus (perturbPhi x) a b⟫_ℂ∂unitMeasure)=2*Complex.I*b:=by
  simp_rw [perturbPlus_read]
  rw [integral_const_mul,perturbPhi_norm_integral,mul_one]

theorem perturbMinus_integrated (a b:ℂ):
    (∫ x,⟪spinJ (spin0Embed (perturbPhi x)),perturbMinus (perturbPhi x) a b⟫_ℂ∂unitMeasure)=2*Complex.I*a:=by
  simp_rw [perturbMinus_read]
  rw [integral_const_mul,perturbPhi_norm_integral,mul_one]

theorem neutral_lifting_block_norm (a b:ℂ):
    ‖∫ x,⟪spin0Embed (perturbPhi x),perturbPlus (perturbPhi x) a b⟫_ℂ∂unitMeasure‖^2+
    ‖∫ x,⟪spinJ (spin0Embed (perturbPhi x)),perturbMinus (perturbPhi x) a b⟫_ℂ∂unitMeasure‖^2=
    4*(‖a‖^2+‖b‖^2):=by
  rw [perturbPlus_integrated,perturbMinus_integrated]
  simp [norm_mul,Complex.norm_I]
  ring

end
end XuGap.NativeMagneticNeutralLift947
#print axioms XuGap.NativeMagneticNeutralLift947.perturbPhi_ground
#print axioms XuGap.NativeMagneticNeutralLift947.perturbPhi_contDiff_two
#print axioms XuGap.NativeMagneticNeutralLift947.perturbPhi_seam
#print axioms XuGap.NativeMagneticNeutralLift947.perturbPhi_norm_integral
#print axioms XuGap.NativeMagneticNeutralLift947.perturbColor_hermitian
#print axioms XuGap.NativeMagneticNeutralLift947.perturbColor_trace
#print axioms XuGap.NativeMagneticNeutralLift947.perturbColor_ad_neutral
#print axioms XuGap.NativeMagneticNeutralLift947.perturbPlus_read
#print axioms XuGap.NativeMagneticNeutralLift947.perturbMinus_read
#print axioms XuGap.NativeMagneticNeutralLift947.perturbPlus_integrated
#print axioms XuGap.NativeMagneticNeutralLift947.perturbMinus_integrated
#print axioms XuGap.NativeMagneticNeutralLift947.neutral_lifting_block_norm
