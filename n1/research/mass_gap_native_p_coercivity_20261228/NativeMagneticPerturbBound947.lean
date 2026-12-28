import XuGap.NativeMagneticNeutralLift947
namespace XuGap.NativeMagneticPerturbBound947
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix InnerProductSpace
open XuGap.NativeGridCells947
open XuGap.MagneticGroundCover947 XuGap.MagneticGammaHermitian947 XuGap.MagneticSpin947 XuGap.NativeMagneticNeutralLift947

def colorMass (p n z:Spin):ℝ:=‖p‖^2+‖n‖^2+2*‖z‖^2

def chargedVariationPlus (phi:ℂ) (u:Spin):Spin := (2*Complex.I*phi) • gamma 0 u
def chargedVariationMinus (phi:ℂ) (u:Spin):Spin := (-2*Complex.I*star phi) • gamma 0 u
def neutralVariation (phi:ℂ) (p n:Spin):Spin :=
  (Complex.I*star phi) • gamma 0 p-(Complex.I*phi) • gamma 0 n

/-- The remaining actual color commutators in the same basis
as perturbColor_ad_neutral, with neutral σ3 unnormalized and
both charged E± normalized. -/
theorem perturbColor_ad_plus (z:ℂ):
    (-Complex.I) • (perturbColor z*plusColor-plusColor*perturbColor z)=
      (Complex.I*star z) • neutralColor:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturbColor,neutralColor,plusColor,Matrix.mul_apply,Fin.sum_univ_two]
theorem perturbColor_ad_minus (z:ℂ):
    (-Complex.I) • (perturbColor z*minusColor-minusColor*perturbColor z)=
      (-Complex.I*z) • neutralColor:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturbColor,neutralColor,minusColor,Matrix.mul_apply,Fin.sum_univ_two]

theorem gamma0_norm (v:Spin):‖gamma 0 v‖=‖v‖:=gamma_norm 0 v

/-- Exact physical adjoint trace weighting: neutral σ3 carries
twice the norm squared of either charged E±. The actual offdiagonal
perturbation operator has pointwise norm at most 2|φ|. -/
theorem perturbation_color_bound (phi:ℂ) (p n z:Spin):
    colorMass (chargedVariationPlus phi z) (chargedVariationMinus phi z) (neutralVariation phi p n) ≤
      4*‖phi‖^2*colorMass p n z:=by
  have hneut : ‖neutralVariation phi p n‖^2≤2*‖phi‖^2*(‖p‖^2+‖n‖^2):=by
    unfold neutralVariation
    have h0:=norm_sub_le ((Complex.I*star phi) • gamma 0 p) ((Complex.I*phi) • gamma 0 n)
    have h1:=pow_le_pow_left₀ (norm_nonneg _) h0 2
    simp [norm_smul,norm_mul,Complex.norm_I,norm_star,gamma0_norm] at h1
    refine h1.trans ?_
    nlinarith [sq_nonneg (‖phi‖*‖p‖-‖phi‖*‖n‖)]
  unfold colorMass chargedVariationPlus chargedVariationMinus
  simp only [norm_smul,norm_mul,Complex.norm_I,norm_star,norm_neg,gamma0_norm]
  norm_num
  nlinarith only [hneut]

/-- Neutral opposite input physical mass (including the σ3 weight)
and its exact integrated charged ground rows. This gives a uniform
leading perturbation norm ratio sqrt(2) on the neutral two-plane. -/
theorem neutral_lifting_physical_mass (a b:ℂ):
    ‖∫ x,⟪spin0Embed (perturbPhi x),perturbPlus (perturbPhi x) a b⟫_ℂ∂unitMeasure‖^2+
    ‖∫ x,⟪spinJ (spin0Embed (perturbPhi x)),perturbMinus (perturbPhi x) a b⟫_ℂ∂unitMeasure‖^2=
    2*colorMass 0 0 (neutralMinusSpin a b):=by
  rw [neutral_lifting_block_norm]
  unfold colorMass
  simp only [norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_add]
  rw [PiLp.norm_sq_eq_of_L2]
  simp [neutralMinusSpin,Fin.sum_univ_four]
  ring

end
end XuGap.NativeMagneticPerturbBound947
#print axioms XuGap.NativeMagneticPerturbBound947.perturbColor_ad_plus
#print axioms XuGap.NativeMagneticPerturbBound947.perturbColor_ad_minus
#print axioms XuGap.NativeMagneticPerturbBound947.gamma0_norm
#print axioms XuGap.NativeMagneticPerturbBound947.perturbation_color_bound
#print axioms XuGap.NativeMagneticPerturbBound947.neutral_lifting_physical_mass
