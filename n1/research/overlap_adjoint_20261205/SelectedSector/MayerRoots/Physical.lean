import MayerRoots.Tails

/-! Route the original finite selection to the common physical derivative theorem. Its starting coordinate belongs to its support even at zero halo. -/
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

omit [Fintype I] [DecidableEq I] in
theorem located (H r N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (loc : I ↪ Coordinate (l*m)) (q : RatioLabel (Coordinate (l*m)) I) :
    0 ≤ speed N P o loc q ∧ ∃ x ∈ support (cell l m (AxialCopies.center l)) H r loc q,
      speed N P o loc q ≤ cost N*(1+(nativeSupDist x o:ℝ))^P := by
  have e : loc (start q) ∈ ratioFullReads loc q := by rw [RatioSupport.decompose]; simp
  refine ⟨speed_nn _ _ _ _ _,cell l m (AxialCopies.center l) (loc (start q)),
    RatioSupport.at_read _ loc e (by rw [OccupiedCover.distance_self]; exact Nat.zero_le _),?_⟩
  rw [speed,tau,project,AxialCopies.cell_at]
  exact le_rfl

include all ht cap le hz in
theorem finite (v : Finset (RatioLabel (Coordinate (l*m)) I)) :
    Joint T ((∑ i ∈ v, speed N P o loc i)^n * ∏ i ∈ v, (Real.exp (2+8*K)*p i)) V h
      (fun z Z => term (Y Z) O (a Z) β g loc v z) := by
  let lab : v ↪ RatioLabel (Coordinate (l*m)) I := Function.Embedding.subtype (· ∈ v)
  have b := ((all lab).2 T ht cap).1 n le o h hz
  unfold term
  simp_rw [← Finset.prod_coe_sort v,← Finset.sum_coe_sort v]
  exact b

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.located
#print axioms XuGap.MayerRoots.finite
