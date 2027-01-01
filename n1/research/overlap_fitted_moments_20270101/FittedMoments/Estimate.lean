import FittedMoments.Common
import FittedMoments.PowersPaid

/-! The original response is small after every common polynomial cost. No coefficient price on a centered insertion is an input. -/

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

theorem paid (p : Scan tr) {f : ℕ → ℕ → ℝ} (h : Common tr f) (j k : ℕ) (o : Odd j) :
    ∀ᶠ i in atTop, Tendsto (fun N => |f i N| * mixed (regulator tr i N) j k) atTop (𝓝 0) := by
  obtain ⟨b,g⟩ := h.mul (common_const tr (fun _ => multiplier j ^ k))
  filter_upwards [powers_of_scan p j o k b,scan_bound p j k o] with i q s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · exact Eventually.of_forall fun N => mul_nonneg (abs_nonneg _) (mixed_nn _ _ _)
  filter_upwards [g i,s] with N a t
  have u := (odd_le _ _ k).trans t
  refine (mul_le_mul_of_nonneg_left (mixed_le u) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (adjacent_nn _ _ _)
  rw [abs_mul] at a
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans a

theorem fixed_word (p : Scan tr) (R : Renormalization tr) (w : Word) (d j : ℕ)
    (h : ∀ x ∈ w, x.1 ∈ Label.dim d) (o : Odd j) (b : w.length * d ≤ 6*j) :
    ∀ᶠ i in atTop, Tendsto (fun N => ‖remainder R i N w‖) atTop (𝓝 0) := by
  filter_upwards [paid p (common_bill R j w h) j w.length o] with i q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [available tr i (j+1)] with N c
  exact (finite R i N w h b ⟨c.1,o,c.2⟩).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mixed_nn _ _ _))

theorem estimate (p : Scan tr) (R : Renormalization tr) (w : Word) :
    ∀ᶠ i in atTop, Tendsto (fun N => ‖remainder R i N w‖) atTop (𝓝 0) := by
  obtain ⟨d,e⟩ := word_dimension w
  exact fixed_word p R w d (cover (w.length*d)) e (odd_cover _) ((cover_iff (odd_cover _)).mpr le_rfl)

end FittedMoments

#print axioms FittedMoments.paid
#print axioms FittedMoments.fixed_word
#print axioms FittedMoments.estimate
