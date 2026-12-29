import D4Bridge.MarginalWitness
import D4Bridge.MarginalBudget

/-! Keep the complete neutral comparison and its short profile normalization. A single cofinal marginal lower bound prices the real part of that same scalar. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid
open XuGap.MagneticMixedDerivatives947 (MagCoord)

variable {S : MagneticScales} {f g : MagCoord → ℝ}
    {ι : Type*} {s : Filter ι} {D : ι → Micro S} {ξ : ℂ}
variable {k : ℕ → MagCoord × MagCoord → ℂ}
variable {G₁ E F T I₁ J₁ α : Type*} [Group G₁] [MeasurableSpace G₁]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup T] [Module ℂ T] {l₀ : Filter α}
    {P₁ : Separated I₁ E} {Q₁ : Separated J₁ F}
    {M₀ : MovingProbes P₁ l₀} {N₀ : MovingProbes Q₁ l₀}
    {R₀ : NeutralRing G₁ E F T} {m₀ : E →ₗ[ℂ] ℂ}
variable [l₀.NeBot] [MeasurableMul G₁] [NormedSpace ℝ E] [NormedSpace ℝ F]
variable [s.NeBot]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

theorem marginal_price
    (L : LocalComparison R₀ M₀ N₀ m₀ ξ D s k)
    (he : ∀ᶠ t in s, Even (D t).side)
    (hf : cutProfiles f g) (hg : commonBox f g) (hp : 0 < profileValue S f g)
    {r : ℝ} (hr : 0 < r) (a : ∃ᶠ t in s, r ≤ commonWeight (D t) f g) :
    r / (2 * profileValue S f g) ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0 ∧
      originalEscape D s ∧ ¬ collapsed D s := by
  have h := (common_limits L he).1
  have p := common_weight_limit he h hf hg a
  have pos := (common_weight_iff he h hf hg hp).1.mpr ⟨r,hr,a⟩
  have esc := (scalar_escape_iff he h).2.mp pos
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,pos,(short_real he h).1,esc,
    fun hz => collapse_excludes hz esc⟩
  linarith only [p]

theorem marginal_budget_iff
    (L : LocalComparison R₀ M₀ N₀ m₀ ξ D s k)
    (he : ∀ᶠ t in s, Even (D t).side)
    (hf : cutProfiles f g) (hg : commonBox f g) (hp : 0 < profileValue S f g) :
    0 < ξ.re ↔ ∃ r : ℝ, 0 < r ∧ ∃ᶠ t in s, markedBudget (D t) f g r⁻¹ := by
  have h := (common_weight_iff he (common_limits L he).1 hf hg hp).1
  refine h.trans (exists_congr fun r => and_congr_right fun hr => ?_)
  simp only [marked_budget_iff _ hf.2.2.2.2.1 hf.2.2.2.2.2.1 hr]

#print axioms XuGap.NativeSchwartz.marginal_price
#print axioms XuGap.NativeSchwartz.marginal_budget_iff
end XuGap.NativeSchwartz
