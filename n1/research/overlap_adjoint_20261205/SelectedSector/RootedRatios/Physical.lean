import RootedRatios.Correction

/-! The complete active ratio sum and its original affine quotient. Excluded sites can be introduced before or after the insertion is fixed. -/
namespace XuGap.RootedRatios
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
open IndependentRatios (activity contains depends Local)
variable {m r : ℕ} [NeZero m] (π : G → Site m) {L : ℝ}
variable (a : Active W Y O g K) (gas : Local π r W Y O g 1 L)
  (budget : RatioGas.Control (support π 20 r (Function.Embedding.subtype (· ∈ W.active))) r
    (fun q => Real.exp (2+8*K)*ratioPrice (fullSelectedGram W Y) O (fullSelectedSource W Y)
      (((g^2)⁻¹:ℝ):ℂ) g (Function.Embedding.subtype (· ∈ W.active)) q) 1 L)

def Controlled (π : G → Site m) (r : ℕ) (W : Windows I G) (Y : Rows G R)
    (O : NativeWindowRoster G) (g L : ℝ) : Prop :=
  let A := support π 20 r (Function.Embedding.subtype (· ∈ W.active))
  let b := activity W Y O g (fun _ => 1)
  let w := mean (fullSelectedGram W Y) O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
  (∀ D, Stable A D L b) ∧
    ∀ (s : Finset W.active) (S : Finset (Site m)) (f : (W.active → ℝ) → ℂ),
      contains π r (Function.Embedding.subtype (· ∈ W.active)) s S → depends s f → Measurable f →
      let F := fun z => f (translate W w g z)
      MemLp F (4/3) ν →
      let C := (eLpNorm F (4/3) ν).toReal
      ∀ D, let m := total A D (activity W Y O g F) / total A D b
           ‖m - ∫ z, F z ∂ν‖ ≤ C * (Real.exp (3*L*S.card)-1) ∧
           ‖m‖ ≤ C * Real.exp (3*L*S.card)

theorem constant (g : ℝ) (F : (W.active → ℝ) → ℂ) :
    activity W Y O g F ∅ =
      ∫ z, F z ∂originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹ := by
  simp only [activity,IndependentRatios.weight,term,Finset.prod_empty,one_mul]
  rfl

include a gas budget in
theorem controlled : Controlled π r W Y O g L := by
  refine ⟨fun D => stable _ D _ gas.2.1,?_⟩
  intro s S f e u v F ht C D m₀
  have m := gas.2.2 s S f e u v ht
  have t := relative _ D S _ gas.2.1 _ budget _ (fun j =>
    (IndependentRatios.price _ a ht j).2) m
  rw [← constant W Y O g F]
  exact t

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.Controlled
#print axioms XuGap.RootedRatios.constant
#print axioms XuGap.RootedRatios.controlled
