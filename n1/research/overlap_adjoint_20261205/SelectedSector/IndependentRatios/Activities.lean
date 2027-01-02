import IndependentRatios.Separation

/-! The actual Gaussian terms have the two separation laws, absolute convergence, and geometric tails with the original fourth-norm dual cost of each insertion. -/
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
variable {α L : ℝ} (ha : 0 ≤ α)
  (budget : RatioGas.Control (support π 20 r loc) r
    (fun q => Real.exp (2+8*K)*ratioPrice A O j β g loc q) α L)

structure Vacuum {L : Type} (A : L → Finset (Site m)) (r : ℕ)
    (α R : ℝ) (b : Finset L → ℂ) : Prop where
  read : ∀ i, (A i).Nonempty
  zero : b ∅ = 1
  sum : Summable b
  product : Separated A ∅ b b
  tail : RatioGas.Bounds A r (fun v => ‖b v‖) α R 1
  positive : 0 < R
  small : RatioGas.volume r * R ≤ 1/2

structure Inserted {L : Type} (A : L → Finset (Site m)) (r : ℕ)
    (α R : ℝ) (b : Finset L → ℂ) (S : Finset (Site m)) (f : Finset L → ℂ) (D : ℝ) : Prop where
  sum : Summable f
  product : Separated A S f b
  tail : RatioGas.Bounds A r (fun v => ‖f v‖) α R D
  nonneg : 0 ≤ D

include a ht ha budget in
theorem tails :
    RatioGas.Bounds (support π 20 r loc) r (fun v => ‖weight A O j β g loc f v‖) α L
      (eLpNorm f (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹)).toReal :=
  RatioGas.Control.bounds _ _ _ ha _ (fun _ => norm_nonneg _)
    (fun v => (price loc a ht v).2) ENNReal.toReal_nonneg budget

include a w p ha budget in
theorem base :
    Vacuum (support π 20 r loc) r α L (weight A O j β g loc fun _ => 1) := by
  letI := originalGaussianProbability944 _ p.inv
  obtain ⟨h,y⟩ := vacuum loc (j:=j) (β:=β) (g:=g) p
  have v := tails π loc a y ha budget
  rw [eLpNorm_const _ (by norm_num) (by exact MeasureTheory.IsProbabilityMeasure.ne_zero _)] at v
  refine ⟨occupied π loc,h,summable loc a y,empty π loc a p w,?_,budget.1,budget.2.1⟩
  simpa using v

include a ht hf p w ha budget in
theorem marked {s : Finset I} {S : Finset (Site m)} (x : contains π r loc s S)
    (h : depends s f) :
    Inserted (support π 20 r loc) r α L (weight A O j β g loc fun _ => 1) S
      (weight A O j β g loc f)
      (eLpNorm f (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹)).toReal :=
  ⟨summable loc a ht,inserted π loc a hf ht p w x h,tails π loc a ht ha budget,ENNReal.toReal_nonneg⟩

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.Vacuum
#print axioms XuGap.IndependentRatios.Inserted
#print axioms XuGap.IndependentRatios.tails
#print axioms XuGap.IndependentRatios.base
#print axioms XuGap.IndependentRatios.marked
