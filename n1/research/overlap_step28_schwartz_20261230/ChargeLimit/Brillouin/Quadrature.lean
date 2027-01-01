import ChargeLimit.Brillouin.Integrate

/-! The free pressure per coarse site converges with error at most K/N, uniformly in the comparison mass, the four cuts and the parity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ+} (cut : Paper.Lattice N) {m : ℝ}, m ∈ Icc (0:ℝ) 1 →
      |finite cut m - pressure m| ≤ K * (N.val:ℝ)⁻¹ := by
  obtain ⟨C,hc,h⟩ := sample_bound
  have hp := cost_nn
  refine ⟨cost*C+1,by positivity,?_⟩
  intro N cut m hm
  rw [expression cut hm]
  have he := integrate (integrable_pick N (mode m)) (mode_int hm) (h N hm hm)
  rw [sub_self,abs_zero,add_zero,← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inv_pos.mpr (period_pos N)).le)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {u : ι → ℝ}

theorem finite_limit (g : ∀ i, Paper.Lattice (n i))
    (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hu : ∀ᶠ i in l, u i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => finite (g i) (u i) - pressure (u i)) l (𝓝 0) := by
  obtain ⟨K,_,h⟩ := uniform
  have ht := hn.inv_tendsto_atTop.const_mul K
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hu] with i hi
  rw [Real.norm_eq_abs]
  exact h _ hi

end ChargeLimit.Brillouin
