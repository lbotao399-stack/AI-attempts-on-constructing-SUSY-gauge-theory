import SelectedSector.History
import SelectedSector.FiniteClock

/-! A single positive fraction of the undivided magnetic marked
integral is enough. The A reading and its massless reference can
use different denominators. Only the original P denominator occurs
on the other side of the inequality. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {Y₀ J₁ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace Y₀] [MeasurableSpace Y₀]
    [Fintype J₁] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure Y₀} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set Y₀} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₁}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)

variable {f f₀ : Period → Cutoff → ℂ} {ξ : ℂ}

def History.margin (f : Period → Cutoff → ℂ) (θ : ℝ) : Prop :=
  ∃ᶠ d in H₀.p, ∃ᶠ t in H₀.c d,
    θ * (∑ j, H₀.N j d t) ≤ H₀.Z d t * (H₀.mass * (f d t).re)

theorem History.margin_lower {θ : ℝ} (ht : 0 < θ) (b : H₀.margin f θ)
    (u : OrderedLimit H₀.p H₀.c f ξ) :
    θ * (S₂.lowerMargin / vacuumCeiling H₀.Cv S₂.x n) ≤ H₀.mass * ξ.re ∧
      0 < H₀.mass ∧ 0 < ξ.re := by
  have hv : 0 < vacuumCeiling H₀.Cv S₂.x n := Real.exp_pos _
  have h : θ * (S₂.lowerMargin / vacuumCeiling H₀.Cv S₂.x n) ≤ H₀.mass * ξ.re := by
    have e := u.scale (H₀.mass:ℂ)
    rw [← Complex.re_ofReal_mul]
    apply e.floor
    apply (b.and_eventually H₀.finite).mono
    rintro d ⟨k,hk⟩
    apply (k.and_eventually hk).mono
    rintro t ⟨a,hz,hm⟩
    rw [History.reading,← Finset.sum_div] at hm
    rw [Complex.re_ofReal_mul]
    apply (mul_le_mul_of_nonneg_left hm ht.le).trans
    rw [←mul_div_assoc,div_le_iff₀ hz,mul_comm (H₀.mass * _)]
    exact a
  have k := (mul_pos ht (div_pos S₂.lowerMargin_pos hv)).trans_le h
  have hn := pos_of_mul_pos_right k H₀.nonneg
  exact ⟨h,pos_of_mul_pos_left k hn.le,hn⟩

omit [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] in
theorem History.transfer (u : OrderedLimit H₀.p H₀.c f ξ)
    (e : ∀ᶠ d in H₀.p, Tendsto (fun t => f d t - f₀ d t) (H₀.c d) (𝓝 0)) :
    OrderedLimit H₀.p H₀.c f₀ ξ := by
  obtain ⟨v,hv,tv⟩ := u
  refine ⟨v,?_,tv⟩
  filter_upwards [hv,e] with d hd he
  simpa only [sub_sub_cancel,sub_zero] using hd.sub he

#print axioms XuGap.SelectedSector.History.margin
#print axioms XuGap.SelectedSector.History.margin_lower
#print axioms XuGap.SelectedSector.History.transfer
end XuGap.SelectedSector
