import SelectedSector.MeasuredFloor
import SelectedSector.FlatReading

/-! A lower bound through approximate held-link histories.
The terminal box is fixed. No joint choice of bases or of orders
on different chart points is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open MagneticGrid
open ActualFiniteSU2OverlapU01 (Config linkMeasure)
variable {S : MagneticScales} [NeZero S.n] {f : ℕ → Config S.n → ℝ}

def flatPatch (S : MagneticScales) [NeZero S.n] (f : ℕ → Config S.n → ℝ) : Prop :=
  ∀ c : ℕ → ℕ, StrictMono c → ∃ d : ℕ → ℕ, StrictMono d ∧
    ∃ s : Set (Config S.n), linkMeasure S.n s ≠ 0 ∧ ∃ error : ℕ → Config S.n → ℝ,
    TendstoInMeasure ((linkMeasure S.n).restrict s) error atTop 0 ∧
    ∀ᵐ V ∂(linkMeasure S.n).restrict s, ∃ t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2),
      ∃ w < Real.log 2, ∃ e : ℝ, ∀ᶠ j in atTop, ∃ C a r W : ℝ, ∃ h : VacuumTime S C a r W,
        ∃ z : FlatReading h t w e, z.reads (f (c (d j)) V + error j V)

theorem flat_patch_lower (h : flatPatch S f) (int : ∀ n, Integrable (f n) (linkMeasure S.n))
    (pos : ∀ n V, 0 ≤ f n V) : ∃ b > 0, ∀ᶠ n in atTop, b ≤ ∫ V, f n V ∂linkMeasure S.n := by
  refine integral_survives int pos fun c hc => ?_
  obtain ⟨d,hd,s,hs,error,he,ht⟩ := h c hc
  refine ⟨d,hd,s,hs,error,he,?_⟩
  filter_upwards [ht] with V hV
  obtain ⟨t,w,hw,e,hq⟩ := hV
  have hp := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp hw
  refine ⟨_,mul_pos (Real.exp_pos e) (mul_pos (flat_volume_pos S.n) (sub_pos.mpr hp)),?_⟩
  filter_upwards [hq] with j hj
  obtain ⟨C,a,r,W,h',z,hz⟩ := hj
  exact z.lower_bound hw hz

#print axioms XuGap.SelectedSector.flatPatch
#print axioms XuGap.SelectedSector.flat_patch_lower
end XuGap.SelectedSector
