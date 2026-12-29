import BorelReading
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identification by pointwise series

Use a subsequence of finite sums cofinal in the countable mode set.
The reference measure can be infinite.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace E07.Review
variable {W V I : Type*} [MeasurableSpace W] [NormedAddCommGroup V]
    {μ : Measure W}

theorem sum_representatives (f : I → Lp V 1 μ) (s : Finset I) :
    ∀ᵐ w ∂μ, (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero V 1 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j),ih] with w hw h
    rw [hw, Pi.add_apply,h]

theorem series_representatives [Countable I] {f : I → Lp V 1 μ}
    {g : Lp V 1 μ} (h : HasSum f g) {z : W → V}
    (ident : ∀ᵐ w ∂μ, HasSum (fun i => f i w) (z w)) : ⇑g =ᵐ[μ] z := by
  change Tendsto (fun s : Finset I => ∑ i ∈ s, f i) atTop (𝓝 g) at h
  obtain ⟨ns,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae'
  have e := ae_all_iff.mpr (fun k => sum_representatives f (ns k))
  filter_upwards [e,ha,ident] with w hw hlim he
  simp only [hw] at hlim
  exact tendsto_nhds_unique hlim (he.comp hn)

#print axioms E07.Review.sum_representatives
#print axioms E07.Review.series_representatives
end E07.Review
