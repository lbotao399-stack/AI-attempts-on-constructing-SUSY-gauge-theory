import IndependentRatios.Supports

/-! The activity with any fourth-norm dual insertion and the vacuum activity have absolutely summable moduli before any spatial restriction. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ActualPrincipalGramSpectral851 (actualWindow)
open ActualNativeFaceSelectorBall851 (Site nativeSupDist)
open RatioSupport (support)
open MayerSeries (All term charge)
open scoped ENNReal Classical
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {m r : ℕ} [NeZero m] (π : G → Site m) (loc : I ↪ G)
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ} {g K : ℝ}
  {u v : Finset (RatioLabel G I)}
variable (a : All A O j β g loc K)
    {f : (I → ℝ) → ℂ} (hf : Measurable f)
    (ht : MemLp f (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹))
    (p : (actualWindow (actualSymCovariance A O) loc).PosDef)
    (w : LocalRatios.Range π r (actualSymCovariance A O))

def weight (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ) (β : ℂ)
    (g : ℝ) (loc : I ↪ G) (f : (I → ℝ) → ℂ) (u : Finset (RatioLabel G I)) :=
  ∫ z, term A O j β g loc u z * f z ∂originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹

include a ht in
theorem price (u : Finset (RatioLabel G I)) :
    let ν := originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹
    Integrable (fun z => term A O j β g loc u z * f z) ν ∧
    ‖weight A O j β g loc f u‖ ≤ (eLpNorm f (4/3) ν).toReal * charge A O j β g loc K u := by
  have h := MayerSeries.valued a u
  have v := MayerSeries.insert_bound h.1 h.2 (MayerSeries.nonnegative _) ht
  exact ⟨v.1,(norm_integral_le_integral_norm _).trans (v.2.trans_eq (mul_comm _ _))⟩

include a ht in
theorem summable : Summable (weight A O j β g loc f) := by
  have h := (MayerSeries.charged a).1.mul_left
    (eLpNorm f (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹)).toReal
  exact h.of_norm_bounded (fun u => (price loc a ht u).2)

include p in
theorem vacuum :
    weight A O j β g loc (fun _ => 1) ∅ = 1 ∧
    MemLp (fun _ => (1:ℂ)) (4/3)
      (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹) := by
  letI := originalGaussianProbability944 _ p.inv
  exact ⟨by simp [weight,term],memLp_const _⟩

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.weight
#print axioms XuGap.IndependentRatios.price
#print axioms XuGap.IndependentRatios.summable
#print axioms XuGap.IndependentRatios.vacuum
