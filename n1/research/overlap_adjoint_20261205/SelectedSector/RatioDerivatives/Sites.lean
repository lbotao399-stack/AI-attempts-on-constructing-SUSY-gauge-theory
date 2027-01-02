import RatioDerivatives.Raw

/-! A fixed finite derivative multiplier is absorbed before the site sum. The threshold precedes the period, injection and every ordered chain. -/
namespace XuGap.RatioDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {σ α D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}

def Small (l m : ℕ) [NeZero l] [NeZero m] (H r : ℕ) (loc : I ↪ Coordinate (l*m))
    (α σ : ℝ) (p : RatioLabel (Coordinate (l*m)) I → ℝ) : Prop :=
  (∀ q, 0 ≤ p q) ∧ ∀ y,
    let f := RatioSupport.hit (cell l m (AxialCopies.center l)) H r loc y α p
    Summable f ∧ (∑' q, f q) ≤ Real.exp (-(σ/400)*r)

theorem sites (l : ℕ) [NeZero l] (hσ : 0 < σ) (ha : 0 ≤ α) (hk : 0 ≤ K)
    (H : ℕ) (D c M B T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ r : ℕ, (r:ℝ) = R →
      ∀ {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
        (loc : I ↪ Coordinate (l*m)), Small l m H r loc α σ
          (fun q => K*uniform (cell l m (AxialCopies.center l)) loc σ r D c M B T q) := by
  have fade := RatioSupport.fade (by positivity : 0 < σ/400) K
  filter_upwards [RatioSupport.physical l hσ ha H D c M B T,
    fade.eventually_lt_const zero_lt_one] with R price low
  intro r h m _ I _ _ loc
  subst R
  let π := cell l m (AxialCopies.center l)
  let p := uniform π loc σ r D c M B T
  refine ⟨fun q => mul_nonneg hk (RatioSupport.uniform_nn π loc q),fun y => ?_⟩
  have u := price r rfl (AxialCopies.center l) loc y
  have e : RatioSupport.hit π H r loc y α (fun q => K*p q) =
      fun q => K*RatioSupport.hit π H r loc y α p q := by
    funext q
    unfold RatioSupport.hit
    split <;> ring
  change Summable (RatioSupport.hit π H r loc y α (fun q => K*p q)) ∧ _
  rw [e]
  refine ⟨u.1.mul_left _,?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left u.2 hk).trans ?_
  rw [show -(σ/200)*(r:ℝ) = -(σ/400)*r + -(σ/400)*r by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) low.le

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.Small
#print axioms XuGap.RatioDerivatives.sites
