import MayerRoots.Insertion

/-! Absolute and signed integrated sums under a common law, with a simultaneous insertion bound and the full original ordered derivative. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (ordered slots regular successive)
open RatioDerivatives (Controlled)
open Filter Topology
open scoped ContDiff
variable {m n N : ℕ} {h : Fin n → Link m → Fin 3 → ℝ} {V : Config m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D x : ℝ} {f : Config m → ℂ}
    {Γ : Type}
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open PhysicalWindows (Coordinate cell roster radius)
open RatioSupport (uniform start)
open RatioDerivatives (Estimate Small)
open LocalRows (tau tau_nn)
open ColumnWeights (project)
open Matrix MeasureTheory
open scoped ENNReal
variable {l P : ℕ} [NeZero l] [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {β : ℂ} {g K : ℝ} {loc : I ↪ Coordinate (l*m)}
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
open MayerDerivatives (All Joint total speed cost speed_nn)
open MayerSeries (term)
open RatioGas (Control)
open RatioSupport (support)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open scoped Classical
variable {t₀ α L : ℝ} {H r : ℕ} {T : Matrix I I ℝ}
    (all : All N P V t₀ Y a O β g loc p K)
    (ht : T.PosDef) (cap : (K • (1 : Matrix I I ℝ)-T).PosSemidef)
    (le : n ≤ N) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (ha : 0 ≤ α) (w : Control (support (cell l m (AxialCopies.center l)) H r loc) r
      (fun i => 2^N*(Real.exp (2+8*K)*p i)) (α+1) L)
variable (F : Finset (RatioLabel (Coordinate (l*m)) I) → (I → ℝ) → ℂ)
    (hc : 0 ≤ C)
    (ins : ∀ v, MemLp (F v) (4/3) (originalGaussianMeasure944 T⁻¹))
    (price : ∀ v, (eLpNorm (F v) (4/3) (originalGaussianMeasure944 T⁻¹)).toReal ≤ C)

def Integrated (N P H r : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (α L C : ℝ)
    (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (loc : I ↪ Coordinate (l*m)) (T : Matrix I I ℝ)
    (F : Finset (RatioLabel (Coordinate (l*m)) I) → (I → ℝ) → ℂ) : Prop :=
  let ν := originalGaussianMeasure944 T⁻¹
  let f := fun v z => marked V h Y a O β g loc v z * F v z
  let A := support (cell l m (AxialCopies.center l)) H r loc
  (∀ v, Integrable (f v) ν) ∧
    Tails A r o (fun v => ∫ z, ‖f v z‖ ∂ν) α L (C*loss N P r) ∧
    Tails A r o (fun v => ‖∫ z, f v z ∂ν‖) α L (C*loss N P r)

include all ht cap le hz ha w hc ins price in
theorem integrated : Integrated N P H r o α L C V h Y a O β g loc T F := by
  have b := insertion all ht cap le hz F ins price
  have e := located H r N P o loc
  exact ⟨fun v => (b v).1,
    tails (fun v => integral_nonneg fun z => norm_nonneg _) (nonnegative all) hc le e
      (fun v => (b v).2) ha w,
    tails (fun _ => norm_nonneg _) (nonnegative all) hc le e
      (fun v => (norm_integral_le_integral_norm _).trans (b v).2) ha w⟩

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.Integrated
#print axioms XuGap.MayerRoots.integrated
