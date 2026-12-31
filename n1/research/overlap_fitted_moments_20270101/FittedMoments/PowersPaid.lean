import FittedMoments.Scan
import FittedMoments.Gain

/-! An eventual bound by one suffices for every fixed power. The period threshold may depend on the requested power. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {tr : Trajectory} {i j k l : ℕ}

def AllPowers (tr : Trajectory) : Prop :=
  ∀ j : ℕ, Odd j → ∀ k b : ℕ, ∀ᶠ i in atTop,
    Tendsto (fun N => scale tr N ^ b * adjacent (regulator tr i N) j k) atTop (𝓝 0)

theorem bounded (h : Scan tr) (j : ℕ) (o : Odd j) (k b : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      scale tr N ^ b * adjacent (regulator tr i N) j k ≤ 1 := by
  have m : Odd (j+2*b) := by obtain ⟨s,rfl⟩ := o; exact ⟨s+b,by omega⟩
  filter_upwards [scan_bound h (j+2*b) k m,gain tr j k b] with i u v
  filter_upwards [u,v,scale_ge tr 1] with N a e w
  have q := pow_le_pow_right₀ w (show b ≤ 4*b by omega)
  exact (mul_le_mul_of_nonneg_right q (adjacent_nn _ _ _)).trans (e.trans a)

theorem powers_of_scan (h : Scan tr) : AllPowers tr := by
  intro j o k b
  filter_upwards [bounded h j o k (b+1)] with i g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tr.a_lim
  · exact Eventually.of_forall fun N =>
      mul_nonneg (pow_nonneg (scale_pos _ _).le _) (adjacent_nn _ _ _)
  filter_upwards [g] with N e
  apply le_of_mul_le_mul_left _ (scale_pos tr N)
  rw [← mul_assoc,← pow_succ',show scale tr N * tr.a N = 1 from inv_mul_cancel₀ (tr.a_pos N).ne']
  exact e

theorem powers_iff (tr : Trajectory) : AllPowers tr ↔ Check tr := by
  refine ⟨fun h j o => ?_,fun h => powers_of_scan (scan_of_check h)⟩
  filter_upwards [h j o j 0] with i g
  filter_upwards [g.eventually (gt_mem_nhds zero_lt_one)] with N a
  simpa only [pow_zero,one_mul] using a.le

end FittedMoments

#print axioms FittedMoments.bounded
#print axioms FittedMoments.powers_of_scan
#print axioms FittedMoments.powers_iff
