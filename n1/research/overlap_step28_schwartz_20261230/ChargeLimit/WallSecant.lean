import ChargeLimit.WallJacobian

/-! Haar Hessian on arbitrary chart directions, including the free weight and both coarse responses. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}

lemma linear_site (X Y : Chart.Field N) (x : Index N) (t : ℝ) :
    HasDerivAt (fun s => line X Y s x) (Y x) t := by
  simpa only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using!
    ((hasDerivAt_id' t).mul_const (Y x)).const_add (X x)

lemma barrier_first (hp : ∀ e, 0 < Real.cos (X (mid e))) (Y : Chart.Field N) :
    fderiv ℝ barrier X Y = ∑ e, Real.tan (X (mid e)) * Y (mid e) := by
  have h := Chart.first (f:=barrier) (u:=Y) (x:=X) (t:=0)
    (by rw [Chart.start]; exact barrier_at hp)
  rw [Chart.start] at h
  apply h.unique
  unfold barrier
  apply HasDerivAt.fun_sum
  intro e _
  have hh : 0 < Real.cos (line X Y 0 (mid e)) := by rw [Chart.start]; exact hp e
  have he := (log_cos_deriv hh).comp 0 (linear_site X Y _ 0)
  rw [Chart.start] at he
  exact he

lemma barrier_second (hx : ‖X‖ ≤ 1) (Y Z : Chart.Field N) :
    hessian barrier X Y Z = ∑ e, secSq (X (mid e)) * Y (mid e) * Z (mid e) := by
  have h := Chart.second (f:=barrier) (u:=Y) (x:=X) (t:=0)
    (by rw [Chart.start]; exact barrier_smooth hx) Z
  rw [Chart.start] at h
  apply h.unique
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e, 0 < Real.cos (line X Y t (mid e)) := by
    refine eventually_all.mpr fun e => ?_
    exact (Real.continuous_cos.tendsto _ |>.comp (linear_site X Y (mid e) 0).continuousAt.tendsto).eventually
      (lt_mem_nhds (by simpa using cos_pos hx e))
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun t =>
      ∑ e, Real.tan (line X Y t (mid e)) * Z (mid e))
  swap
  · exact hp.mono fun _ ht => barrier_first ht Z
  apply HasDerivAt.fun_sum
  intro e _
  have hh : 0 < Real.cos (line X Y 0 (mid e)) := hp.self_of_nhds e
  have he := ((Real.hasDerivAt_tan hh.ne').comp 0 (linear_site X Y _ 0)).mul_const (Z (mid e))
  rw [Chart.start] at he
  exact he

end ChargeLimit.BoxLaw
