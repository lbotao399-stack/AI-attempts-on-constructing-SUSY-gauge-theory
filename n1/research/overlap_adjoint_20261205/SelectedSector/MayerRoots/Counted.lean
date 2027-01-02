import MayerRoots.Select

/-! Both ordered tails and signed regroupings on the very same covariance, with no separate input for countability or integrability. -/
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

open RatioGas (anchored pointed volume)
variable {σ : ℝ}

def Counted (N P H r : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (α σ L C : ℝ)
    (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (loc : I ↪ Coordinate (l*m)) (T : Matrix I I ℝ)
    (F : Finset (RatioLabel (Coordinate (l*m)) I) → (I → ℝ) → ℂ) : Prop :=
  let ν := originalGaussianMeasure944 T⁻¹
  let f := fun v z => marked V h Y a O β g loc v z * F v z
  let A := support (cell l m (AxialCopies.center l)) H r loc
  Integrated N P H r o α L C V h Y a O β g loc T F ∧
    Small A r o (fun v => ∫ z, ‖f v z‖ ∂ν) α σ C ∧
    Small A r o (fun v => ‖∫ z, f v z ∂ν‖) α σ C ∧
    ∀ d (w : Finset (RatioLabel (Coordinate (l*m)) I) → ℂ),
      ((∀ v, ‖w v‖ ≤ pointed A o r (fun _ => 1) α d v) →
        Exchange ν (C*Real.exp (-(σ/1600)*r*(d+1))) (fun v z => w v*f v z)) ∧
      ∀ S, o ∈ S → (∀ v, ‖w v‖ ≤ anchored A S r (fun _ => 1) α d v) →
        Exchange ν (C * loss N P r * Real.exp ((α+1) * OccupiedCover.coverNumber r S) *
          (volume r*L)^d * Real.exp ((volume r)⁻¹*S.card)) (fun v z => w v*f v z)

include all ht cap le hz ha w hc ins price in
theorem counted (dec : loss N P r*L ≤ Real.exp (-(σ/1600)*r))
    (vol : volume r*L ≤ Real.exp (-(σ/1600)*r)) :
    Counted N P H r o α σ L C V h Y a O β g loc T F := by
  letI := MayerSeries.countable (G:=Coordinate (l*m)) (I:=I)
  have d := integrated all ht cap le hz ha w F hc ins price
  have a := small hc w.1.le dec vol d.2.1
  have b := small hc w.1.le dec vol d.2.2
  exact ⟨d,a,b,fun k w => ⟨selected d.1 w a k,fun _ ho => region d.1 w d.2.1 k ho⟩⟩

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.Counted
#print axioms XuGap.MayerRoots.counted
