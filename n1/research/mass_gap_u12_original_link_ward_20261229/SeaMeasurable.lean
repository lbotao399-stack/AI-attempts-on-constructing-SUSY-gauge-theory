import XuGap.SeaLimit
import XuGap.SeaClosed
import XuGap.SeaEnumeration

/-!
# Whole-space projections and sums with history-dependent tests

The Borel conclusion holds even if the spectral resolutions arose by
unrelated basis choices at every draw. Tests can examine the whole
configuration as well as the selected height and projection.
-/

noncomputable section
open scoped Matrix BigOperators
open Filter MeasureTheory Topology TopologicalSpace
namespace XuGap.Measured.Sea

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {B : Ω → Matrix I I ℂ} {x : Ω → ℝ} (H : ∀ z, Heights (B z))

theorem peak_meas (hb : Measurable B) (hx : Measurable x) (k : ℕ) :
    Measurable (fun z => (peak (B z) (x z))^k) := by
  have hc : Continuous (fun p : Matrix I I ℂ × ℝ => (peak p.1 p.2)^k) := by
    unfold peak level
    exact (continuous_const.sub ((continuous_fst.sub
      ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)).pow 2)).pow k
  exact hc.measurable2 (c := fun M r => (peak M r)^k) hb hx

theorem bounded_projection (hb : Measurable B) (hx : Measurable x)
    (hr : ∀ z, 0 ≤ x z ∧ x z ≤ 1) : Measurable (fun z => (H z).P (x z)) := by
  letI : PseudoMetrizableSpace (Matrix I I ℂ) :=
    inferInstanceAs (PseudoMetrizableSpace (I → I → ℂ))
  apply measurable_of_tendsto_metrizable (peak_meas hb hx)
  exact tendsto_pi_nhds.mpr fun z => peak_limit (H z) _ (hr z)

theorem projection_meas (hb : Measurable B) (hx : Measurable x) :
    Measurable (fun z => (H z).P (x z)) := by
  let y : Ω → ℝ := fun z => max 0 (min 1 (x z))
  have hy : Measurable y := measurable_const.max (measurable_const.min hx)
  have h := bounded_projection H hb hy
    (fun z => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have e : (fun z => (H z).P (x z)) = fun z =>
      if 0 ≤ x z ∧ x z ≤ 1 then (H z).P (y z) else 0 := by
    funext z
    split
    · next ht => rw [show y z = x z from (by simp [y,min_eq_right ht.2,max_eq_right ht.1])]
    · next ht => exact (H z).outside _ fun hx' => ht ((H z).range _ hx')
  rw [e]
  exact Measurable.ite ((measurableSet_le measurable_const hx).inter
    (measurableSet_le hx measurable_const)) h measurable_const

variable {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [BorelSpace E]

theorem spectral_sum (hb : Measurable B) (g : Ω → ℝ → Matrix I I ℂ → E)
    (hg : ∀ (x : Ω → ℝ) (P : Ω → Matrix I I ℂ), Measurable x → Measurable P →
      Measurable (fun z => g z (x z) (P z)))
    (hz : ∀ z x, g z x 0 = 0) :
    Measurable (fun z => ∑ x ∈ (H z).points, g z x ((H z).P x)) := by
  have e : (fun z => ∑ x ∈ (H z).points, g z x ((H z).P x)) =
      (fun z => ∑ x ∈ active (H z), g z x ((H z).P x)) := by
    funext z
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hn
    have h : (H z).P y = 0 := by
      by_contra he
      exact hn (Finset.mem_filter.mpr ⟨hy,he⟩)
    rw [h,hz]
  rw [e]
  exact sum_meas (f := fun z y => g z y ((H z).P y)) (active_scan H hb)
    fun y hy => hg y _ hy (projection_meas H hb hy)

#print axioms XuGap.Measured.Sea.peak_meas
#print axioms XuGap.Measured.Sea.bounded_projection
#print axioms XuGap.Measured.Sea.projection_meas
#print axioms XuGap.Measured.Sea.spectral_sum

end XuGap.Measured.Sea
