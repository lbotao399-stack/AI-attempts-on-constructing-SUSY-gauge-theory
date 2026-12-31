import ThermalWords.Size

/-! Compactness of the link space supplies a finite coefficient bound for any polynomial in the lattice span. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}

omit [NeZero n] in
theorem constant_size (w : Obs n) : ∃ B, Size (fun _ => w) B := by
  obtain ⟨B,hb,h⟩ := source_bound w
  exact ⟨B,hb,fun _ S hS => (h S (by linarith)).1,
    fun _ S T hS hT => (h S (by linarith)).2 T (by linarith)⟩

theorem good_size (p : P ∈ Good n) : ∃ B, Size P B := by
  induction p using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f,hf,w,rfl⟩ := hg
    obtain ⟨C,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨B,hb⟩ := constant_size w
    exact ⟨_, hb.factor f (abs_nonneg C) (fun U => (hc U trivial).trans (le_abs_self C))⟩
  | zero => exact constant_size 0
  | add p q _ _ ih jh =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨C,hc⟩ := jh
    exact ⟨_,hb.add hc⟩
  | smul a p _ ih =>
    obtain ⟨B,hb⟩ := ih
    exact ⟨_,hb.factor (fun _ => a) (norm_nonneg a) (fun _ => le_rfl)⟩

theorem tested_continuous (p : P ∈ Good n) {S : Config n → Op n} (h : Continuous S) :
    Continuous fun U => Tested P U (S U) := by
  unfold Tested
  induction p using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f,hf,w,rfl⟩ := hg
    simp only [map_smul]
    exact hf.smul ((berezin_smooth w).continuous.comp h)
  | zero => simp [continuous_const]
  | add p q _ _ ih jh => simpa only [Pi.add_apply,map_add] using ih.add jh
  | smul a p _ ih => simpa only [Pi.smul_apply,map_smul] using continuous_const.smul ih

#print axioms ThermalWords.constant_size
#print axioms ThermalWords.good_size
#print axioms ThermalWords.tested_continuous

end ThermalWords
end
