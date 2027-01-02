import MayerDerivatives.All

/-! Any prescribed fixed additional cost per differentiated factor can be paid with the same support account, by choosing the comparison coupling sufficiently small. -/
namespace XuGap.MayerDerivatives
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
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
open ActualNativeFaceSelectorBall851 (Site)
open OccupiedCover (distance_self)
open RatioSupport (hit support hit_nn)
variable {H r : ℕ} {α σ : ℝ} (ha : 0 ≤ α)
    (u : Small l m H r loc α σ p)

open RatioGas (Control volume allowance)
variable {L : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem reserve (u : Small l m H r loc (α+1) σ p) (hl : 0 ≤ L)
    (s : volume r*allowance (σ/4) K r ≤ 1/2) (a : L*Real.exp (-(σ/800)*r) ≤ 1) :
    Control (support (cell l m (AxialCopies.center l)) H r loc) r
      (fun q => L*(Real.exp (2+8*K)*p q)) α (allowance (σ/4) K r) := by
  let π := cell l m (AxialCopies.center l)
  have wn := Real.exp_nonneg (2+8*K)
  refine ⟨RatioGas.positive_allowance _ _ _,s,
    fun q => mul_nonneg hl (mul_nonneg wn (u.1 q)),?_⟩
  intro z J v
  have d := ((u.2 z).1.sum_le_tsum J (fun q _ => hit_nn π loc p u.1 q)).trans (u.2 z).2
  apply le_trans _ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d hl) wn).trans ?_)
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [RatioGas.cost,hit,if_pos (v q hq)]
    exact le_of_eq (by ring)
  unfold allowance
  refine mul_le_mul_of_nonneg_left ?_ wn
  rw [show -(σ/400)*(r:ℝ) = -(σ/800)*r + -(σ/4/200)*r by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) a

theorem delayed (hσ : 0 < σ) (L : ℝ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g₀^2)⁻¹))^2/2 ≤ r →
      L*Real.exp (-(σ/800)*r) ≤ 1 := by
  obtain ⟨A,w⟩ := eventually_atTop.mp ((RatioSupport.fade (by positivity : 0 < σ/800) L).eventually_lt_const
    zero_lt_one)
  filter_upwards [RatioWords.radii hσ A] with g₀ b
  exact fun r hr => (w _ (b _ hr).1).le

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.reserve
#print axioms XuGap.MayerDerivatives.delayed
