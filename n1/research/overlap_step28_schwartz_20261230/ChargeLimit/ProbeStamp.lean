import ChargeLimit.ProbeLift

/-! The chord cost controls the sum over the four slots of every plaquette, including the shortest periodic lattices. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}


open Gibbs (distSq)

abbrev Panel := Fin 4 → Mat
def stamp (p : Face N) (Y : Links (Free N)) : Panel :=
  fun i => offset (fill (1:GaugeField N) Y (slot p i))

lemma stamp_cap (p : Face N) (Y : Links (Free N)) : ‖stamp p Y‖ ≤ 4 :=
  (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr fun _ =>
    (Force.chord_bound _).trans (by norm_num)

lemma stamp_total (Y : Links (Free N)) :
    (∑ p ∈ faces N, ‖stamp p Y‖^2) ≤ 6 * distSq Y 1 := by
  let Z := fill (1:GaugeField N) Y
  let x : Chart.Field N := fun i => if i.2 = 0 then chord (Z i.1) else 0
  have ht : Chart.sq x = distSq Y 1 := by
    rw [← Gibbs.exact_distance (1:GaugeField N),Laplace.unit, Gibbs.cells]
    simp [Chart.sq,x,Gibbs.distSq,chord,Fintype.sum_prod_type,Z]
  rw [← ht]
  refine le_trans (Finset.sum_le_sum (fun p _ => ?_)) (Chart.incidence x)
  rw [Chart.here_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have he := (norm_le_pi_norm (Chart.read p x i) 0).trans (norm_le_pi_norm (Chart.read p x) i)
  simpa only [Chart.read,x,if_pos rfl,Real.norm_eq_abs,chord,abs_norm,stamp,offset,Z] using he

lemma stamp_small (p : Face N) (hp : p ∈ faces N) (Y : Links (Free N)) :
    ‖stamp p Y‖^2 ≤ 6 * distSq Y 1 :=
  (Finset.single_le_sum (f:=fun p => ‖stamp p Y‖^2) (fun _ _ => sq_nonneg _) hp).trans
    (stamp_total Y)

lemma read_small (p : Face N) : ‖(readL p).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  exact norm_le_pi_norm X (slot p i,a)

end ChargeLimit.Laplace.Probe
