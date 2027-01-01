import IndependentRatios.Activities

/-! Take the common affine scalar outside the full countable sum once. It will cancel between the two series. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ActualPrincipalGramSpectral851 (actualWindow)
open ActualNativeFaceSelectorBall851 (Site)
open RatioSupport (support)
open MayerSeries (Active All term charge)
open Sprint19 ActualSelectedGramWindowBinding851
open ActiveLaw (active translate squares Integrated)
open WindowLog (mean energy)
open scoped ENNReal Classical
variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype R]
  (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) {g K : ℝ}
  (a : Active W Y O g K) (hg : 0 < g) (h : Integrated W Y O)

def activity (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g : ℝ) :=
  weight (fullSelectedGram W Y) O (fullSelectedSource W Y) (((g^2)⁻¹:ℝ):ℂ) g
    (Function.Embedding.subtype (· ∈ W.active))

def scalar (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g : ℝ) : ℂ :=
  Real.exp (-energy W Y (mean (fullSelectedGram W Y) O (fullSelectedSource W Y)) / g^2)

theorem nonzero (g : ℝ) : scalar W Y O g ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem affine (g : ℝ) (f : (W.active → ℝ) → ℂ) :
    let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
    (∑' t, ∫ z, MayerSeries.factor W Y O g t z * f z ∂ν) =
      scalar W Y O g * ∑' t, activity W Y O g f t := by
  intro ν
  rw [← tsum_mul_left]
  refine tsum_congr fun t => ?_
  unfold activity weight
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [MayerSeries.factor,Complex.real_smul,scalar,mul_assoc]

theorem denominator (g : ℝ) :
    let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
    (∑' t, ∫ z, MayerSeries.factor W Y O g t z ∂ν) =
      scalar W Y O g * ∑' t, activity W Y O g (fun _ => 1) t := by
  simpa only [mul_one] using affine W Y O g (fun _ => 1)

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.activity
#print axioms XuGap.IndependentRatios.scalar
#print axioms XuGap.IndependentRatios.nonzero
#print axioms XuGap.IndependentRatios.affine
#print axioms XuGap.IndependentRatios.denominator
