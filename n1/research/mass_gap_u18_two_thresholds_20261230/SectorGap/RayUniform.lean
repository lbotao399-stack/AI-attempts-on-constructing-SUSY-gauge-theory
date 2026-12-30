import SectorGap.RayRate
import SectorGap.ProbeRadii
import SectorGap.RayVolume

/-!
# Uniformity on one neighbourhood of the unit separation

At the scalar entry both tags are logarithmic. The product filter
gives one open box and one tail simultaneously. A test function
inside this box may be chosen once for the entire tail.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open SectorGap.Point SectorGap.Probe

def centre : Pair := axis 0 1
def length (y : Pair) := ‖y 1 - y 0‖

theorem unit : length centre = 1 := by
  have z : timePoint 0 = 0 := by ext i; simp [timePoint,EuclideanSpace.single_apply]
  change ‖timePoint 1 - timePoint 0‖ = 1
  rw [z,sub_zero,timePoint,EuclideanSpace.norm_single,norm_one]

theorem continuous_length : Continuous length :=
  ((continuous_apply 1).sub (continuous_apply 0)).norm

theorem scalar_weight (m : ℕ) :
    weight (radius m) 0 1 = (radius m : ℂ) ^ 6 * (m : ℂ)^2 := by
  have e : Real.log (1 / radius m) = m := by
    rw [one_div,Real.log_inv,radius,Real.log_exp,neg_neg]
  change _ * (Real.log (1 / radius m) : ℂ) * (Real.log (1 / radius m) : ℂ) = _
  rw [e,Complex.ofReal_natCast,mul_assoc,← sq]

theorem uniform {Z : ℝ → ℂ} {b : ℂ} (hb : b ≠ 0)
    (h : Tendsto (fun d => weight d 0 1 * Z d) (𝓝[>] 0) (𝓝 b)) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 centre, 0 < length y ∧ ∀ m ≥ N,
      ‖(radius m : ℂ)^6 * (m : ℂ)^2 * Z (radius m * length y) - b‖ ≤ ‖b‖/2 := by
  let l : Filter (ℕ × Pair) := atTop ×ˢ 𝓝 centre
  have t : Tendsto (fun i : ℕ × Pair => radius i.1) l (𝓝[>] 0) :=
    towards.comp tendsto_fst
  have s : Tendsto (fun i : ℕ × Pair => length i.2) l (𝓝 1) := by
    rw [← unit]
    exact (continuous_length.tendsto centre).comp tendsto_snd
  have z := scale_limit t zero_lt_one s h
  simp only [Complex.ofReal_one,inv_one,one_pow,one_mul,scalar_weight] at z
  have ev := (Metric.tendsto_nhds.1 z) _ (half_pos (norm_pos_iff.mpr hb))
  obtain ⟨u,hu,v,hv,sub⟩ := mem_prod_iff.mp ev
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hu
  refine ⟨N,?_⟩
  have pos : ∀ᶠ y in 𝓝 centre, 0 < length y :=
    (continuous_length.tendsto _).eventually_const_lt (unit.symm ▸ zero_lt_one)
  filter_upwards [pos,hv] with y py hy
  refine ⟨py,fun m hm => ?_⟩
  have a := sub (show (m,y) ∈ u ×ˢ v from ⟨hN m hm,hy⟩)
  simpa only [Set.mem_setOf_eq,dist_eq_norm] using a.le

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.unit
#print axioms SectorGap.AxisTest.continuous_length
#print axioms SectorGap.AxisTest.scalar_weight
#print axioms SectorGap.AxisTest.uniform
