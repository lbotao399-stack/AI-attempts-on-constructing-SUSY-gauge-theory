import RootedRatios.Delay

/-! Local observables with exponentially many active arguments still have an exponentially small correction, with the true translated comparison norm. -/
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

def Decay (r : ℕ) (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G)
    (g σ : ℝ) : Prop :=
  let w := mean (fullSelectedGram W Y) O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
  let Z := ∫ x, Real.exp (-squares W Y x / g^2)
  ∀ (s : Finset W.active) (f : (W.active → ℝ) → ℂ), (s.card:ℝ) ≤ Real.exp (σ/800*r) →
    depends s f → Measurable f →
    let F := fun z => f (translate W w g z)
    MemLp F (4/3) ν →
    let C := (eLpNorm F (4/3) ν).toReal
    let b := fun x => Real.exp (-squares W Y x / g^2) • f x
    0 < Z ∧ Integrable b ∧
      ‖Z⁻¹ • (∫ x, b x) - ∫ z, F z ∂ν‖ ≤ C * Real.exp (-(σ/400)*r)

theorem decay {σ : ℝ} (q : Observable π r W Y O g L) (pos : 0 ≤ L)
    (d : ∀ n : ℕ, (n:ℝ) ≤ Real.exp (σ/800*r) →
      Real.exp (3*L*(n*RatioGas.volume r))-1 ≤ Real.exp (-(σ/400)*r)) :
    Decay r W Y O g σ := by
  intro s f n u v F ht
  have e := finite W Y O π q pos s f u v ht
  exact ⟨e.1,e.2.1,e.2.2.1.trans (mul_le_mul_of_nonneg_left (d _ n) ENNReal.toReal_nonneg)⟩

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.Decay
#print axioms XuGap.RootedRatios.decay
