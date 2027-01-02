import RootedRatios.Observable

/-! A prescribed finite set of active coordinates needs only the union of its radius-r balls for covariance separation. -/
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

open OccupiedCover (region region_mass mem_region)

omit [Fintype G] [DecidableEq G] in
theorem enclose (s : Finset W.active) (r : ℕ) :
    ∃ S : Finset (Site m), contains π r (Function.Embedding.subtype (· ∈ W.active)) s S ∧
      (S.card:ℝ) ≤ s.card * RatioGas.volume r := by
  let T := s.image (fun i : W.active => π i)
  refine ⟨region r T,?_,?_⟩
  · intro i hi y e
    exact mem_region.mpr ⟨π i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,e⟩
  have c : T.card ≤ s.card := Finset.card_image_le
  unfold RatioGas.volume
  exact_mod_cast (region_mass T r).trans (Nat.mul_le_mul_right _ c)

theorem finite (q : Observable π r W Y O g L) (pos : 0 ≤ L)
    (s : Finset W.active) (f : (W.active → ℝ) → ℂ) (u : depends s f) (v : Measurable f)
    (ht : MemLp (fun z => f (translate W (mean (fullSelectedGram W Y) O (fullSelectedSource W Y)) g z))
      (4/3) (originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹)) :
    Estimate W Y O g f (3*L*(s.card*RatioGas.volume r)) := by
  obtain ⟨S,e,c⟩ := enclose W π s r
  exact Estimate.mono W Y O (q s S f e u v ht) (mul_le_mul_of_nonneg_left c (by positivity))

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.enclose
#print axioms XuGap.RootedRatios.finite
