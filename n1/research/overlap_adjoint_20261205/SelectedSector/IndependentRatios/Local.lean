import IndependentRatios.Quotient

/-! The original observable on active coordinates remains local after the affine change of integration variables. Its mean is fixed at this sector. -/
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
variable {m r : ℕ} [NeZero m] (π : G → Site m) {α L : ℝ}
  (w : LocalRatios.Range π r (actualSymCovariance (fullSelectedGram W Y) O))
  (p : (active W.active (actualSymCovariance (fullSelectedGram W Y) O)).PosDef)
  (ha : 0 ≤ α)
  (budget : RatioGas.Control (support π 20 r (Function.Embedding.subtype (· ∈ W.active))) r
    (fun q => Real.exp (2+8*K)*ratioPrice (fullSelectedGram W Y) O (fullSelectedSource W Y)
      (((g^2)⁻¹:ℝ):ℂ) g (Function.Embedding.subtype (· ∈ W.active)) q) α L)

def Local (π : G → Site m) (r : ℕ) (W : Windows I G) (Y : Rows G R)
    (O : NativeWindowRoster G) (g α L : ℝ) : Prop :=
  let w := mean (fullSelectedGram W Y) O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
  let loc := Function.Embedding.subtype (· ∈ W.active)
  let A := support π 20 r loc
  let b := activity W Y O g (fun _ => 1)
  Quotient W Y O g ∧ Vacuum A r α L b ∧
    ∀ (s : Finset W.active) (S : Finset (Site m)) (f : (W.active → ℝ) → ℂ),
      contains π r loc s S → depends s f → Measurable f →
      let F := fun z => f (translate W w g z)
      MemLp F (4/3) ν →
        Inserted A r α L b S (activity W Y O g F) (eLpNorm F (4/3) ν).toReal

omit [Fintype G] [DecidableEq G] in
theorem shifted (w : G → ℝ) (g : ℝ) {s : Finset W.active} {f : (W.active → ℝ) → ℂ}
    (u : depends s f) (v : Measurable f) :
    let F := fun z => f (translate W w g z)
    depends s F ∧ Measurable F := by
  refine ⟨?_,v.comp (show Measurable (translate W w g) by unfold translate; fun_prop)⟩
  intro x y e
  exact u _ _ fun i hi => by simp only [translate,Pi.add_apply,Pi.smul_apply,e i hi]

include a hg h w p ha budget in
theorem local_law : Local π r W Y O g α L := by
  let loc := Function.Embedding.subtype (· ∈ W.active)
  refine ⟨quotient W Y O a hg h,base π loc a p w ha budget,?_⟩
  intro s S f e u v F ht
  have b := shifted W (mean (fullSelectedGram W Y) O (fullSelectedSource W Y)) g u v
  exact marked π loc a b.2 ht p w ha budget e b.1

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.Local
#print axioms XuGap.IndependentRatios.shifted
#print axioms XuGap.IndependentRatios.local_law
