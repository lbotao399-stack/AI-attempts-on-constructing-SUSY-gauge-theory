import ChargeLimit.FSSoft

/-! Dominated convergence for the AP correction at fixed lattice coordinates. No deletion of the first cells. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

lemma power_major (hx : 0 < ‖x‖) : Annulus.power 5 x ≤ VectorLoop.major x := by
  rcases le_total ‖x‖ 1 with h|h
  · rw [Annulus.power,max_eq_left h,one_pow,div_one,VectorLoop.major_inside h]
    exact one_le_div (by positivity) |>.mpr (pow_le_one₀ hx.le h)
  rw [Annulus.power,max_eq_right h,VectorLoop.major_outside h]

lemma low_bound (e : i ≠ j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ+}, 4 ≤ N.val →
    ∀ x : Space, |low N i j x| ≤ C * Annulus.power 5 x := by
  obtain ⟨A,hA,a⟩ := summable_bound e
  obtain ⟨B,hB,b⟩ := Annulus.local_error i j
  refine ⟨(A+B)*2^5,by positivity,?_⟩
  intro N n x
  by_cases hx : x ∈ boxes N
  · rw [low,Set.indicator_of_mem hx,soft,tail_eq hx]
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    rw [center_eq hk,sample]
    have hd := (abs_sub_le _ (lead i j (index k)) _).trans
      (add_le_add (a n k) (b hk))
    rw [← add_mul] at hd
    rw [mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left (Annulus.bound_power 5 hk) (by positivity))
  rw [low,Set.indicator_of_notMem hx,abs_zero]
  exact mul_nonneg (by positivity) (Annulus.power_pos 5 x).le

theorem low_convergence (e : i ≠ j) :
    Tendsto (fun N : ℕ+ => ∫ x, low N i j x) atTop (𝓝 (∫ x, soft i j 0 x)) := by
  obtain ⟨C,hC,h⟩ := low_bound e
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * VectorLoop.major x)
    (Eventually.of_forall fun N => (low_int N i j).aestronglyMeasurable)
    ?_ (VectorLoop.major_int.const_mul C) (Eventually.of_forall (low_limit i j))
  filter_upwards [eventually_four] with N n
  filter_upwards [VectorLoop.ae_pos] with x hx
  rw [Real.norm_eq_abs]
  exact (h n x).trans (mul_le_mul_of_nonneg_left (power_major hx) hC)

end ChargeLimit.FiniteScreen
