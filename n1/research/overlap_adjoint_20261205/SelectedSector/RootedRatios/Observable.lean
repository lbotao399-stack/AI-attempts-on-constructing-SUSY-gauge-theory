import RootedRatios.Physical

/-! Return to the original square integral. The correction subtracts the actual translated window Gaussian expectation before taking the norm. -/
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

def Estimate (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g : ℝ)
    (f : (W.active → ℝ) → ℂ) (B : ℝ) : Prop :=
  let w := mean (fullSelectedGram W Y) O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
  let Z := ∫ x, Real.exp (-squares W Y x / g^2)
  let b := fun x => Real.exp (-squares W Y x / g^2) • f x
  let F := fun z => f (translate W w g z)
  let C := (eLpNorm F (4/3) ν).toReal
  let m := Z⁻¹ • (∫ x, b x)
  0 < Z ∧ Integrable b ∧
    ‖m - ∫ z, F z ∂ν‖ ≤ C * (Real.exp B-1) ∧ ‖m‖ ≤ C * Real.exp B

theorem Estimate.mono {f : (W.active → ℝ) → ℂ} {P Q : ℝ}
    (h : Estimate W Y O g f P) (e : P ≤ Q) : Estimate W Y O g f Q := by
  have a := Real.exp_le_exp.mpr e
  exact ⟨h.1,h.2.1,h.2.2.1.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub a le_rfl) ENNReal.toReal_nonneg),
    h.2.2.2.trans (mul_le_mul_of_nonneg_left a ENNReal.toReal_nonneg)⟩

def Observable (π : G → Site m) (r : ℕ) (W : Windows I G) (Y : Rows G R)
    (O : NativeWindowRoster G) (g L : ℝ) : Prop :=
  let w := mean (fullSelectedGram W Y) O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
  ∀ (s : Finset W.active) (S : Finset (Site m)) (f : (W.active → ℝ) → ℂ),
    contains π r (Function.Embedding.subtype (· ∈ W.active)) s S → depends s f → Measurable f →
    MemLp (fun z => f (translate W w g z)) (4/3) ν → Estimate W Y O g f (3*L*S.card)

include gas in
theorem observable (v : Controlled π r W Y O g L) : Observable π r W Y O g L := by
  intro s S f e u k ht
  obtain ⟨i,d⟩ := gas.1.2.2.2 f k ht
  have t := v.2 s S f e u k ht ∅
  simp only [unrestricted] at t
  refine ⟨gas.1.1,i,?_⟩
  rw [d]
  exact t

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.Estimate
#print axioms XuGap.RootedRatios.Estimate.mono
#print axioms XuGap.RootedRatios.Observable
#print axioms XuGap.RootedRatios.observable
