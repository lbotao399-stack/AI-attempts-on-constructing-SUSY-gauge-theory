import IndependentRatios.Affine

/-! Exact quotient of the two activity sums for the original centered square integral, with the genuine reference density and scalar. -/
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

def Quotient (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g : ℝ) : Prop :=
  let A := fullSelectedGram W Y
  let C := actualSymCovariance A O
  let w := mean A O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active C)⁻¹
  let d := ∑' t, activity W Y O g (fun _ => 1) t
  let Z := ∫ x, Real.exp (-squares W Y x / g^2)
  0 < Z ∧ d ≠ 0 ∧
    scalar W Y O g * d = ((Real.sqrt A⁻¹.det / Real.sqrt C.det *
      Real.exp (-energy W Y (ActiveLaw.minimizer W Y)/g^2) : ℝ) : ℂ) ∧
    ∀ f : (W.active → ℝ) → ℂ, Measurable f →
      let F := fun z => f (translate W w g z)
      MemLp F (4/3) ν →
      let b := fun x => Real.exp (-squares W Y x / g^2) • f x
      Integrable b ∧ Z⁻¹ • (∫ x, b x) = (∑' t, activity W Y O g F t) / d

include a hg h in
theorem quotient : Quotient W Y O g := by
  obtain ⟨z,pos,_,eq,_,read⟩ := MayerSeries.normalized W Y O a hg h
  have e := denominator W Y O g
  rw [e] at pos eq
  refine ⟨z,?_,eq,?_⟩
  · intro u
    rw [u,mul_zero,Complex.zero_re] at pos
    exact lt_irrefl _ pos
  intro f hf F ht
  obtain ⟨i,_,_,q⟩ := read f hf.stronglyMeasurable ht
  refine ⟨i,q.trans ?_⟩
  rw [e,affine W Y O g F,mul_div_mul_left _ _ (nonzero W Y O g)]

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.Quotient
#print axioms XuGap.IndependentRatios.quotient
