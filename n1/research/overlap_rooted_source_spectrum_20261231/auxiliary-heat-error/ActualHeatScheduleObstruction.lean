import PairNormObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! Explicit schedule relation of actual Heat §3 and fixed-period
Trajectory §1. This obstructs a global Hilbert-ket norm comparison
shortcut only; not the actual local, separately fitted RG source. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.Heat
open Filter Asymptotics
open scoped Topology

/-- The exact ceiling of (log y)^2 used in Heat §3. -/
def heatClock (y:ℝ) : ℝ := (⌈(Real.log y)^2⌉ : ℤ)

theorem heatClock_nonneg (y:ℝ) : 0≤heatClock y := by
  unfold heatClock
  exact (sq_nonneg _).trans (Int.le_ceil _)

/-- Reference x, positive inverse coupling slope k, fixed d/a0 >0.
The pair count is C*exp(4*(y-x)/k), where C=6*(d/a0)^4. Its product
with exp(-52*ceil(log(y)^2)) diverges. -/
theorem total_lower_diverges (x k C : ℝ) (hk:0<k) (hC:0<C) :
    Tendsto (fun y:ℝ=>C*Real.exp ((4/k)*(y-x))*Real.exp (-52*heatClock y))
      atTop atTop := by
  let a:ℝ := 4/k
  have ha:0<a := div_pos (by norm_num) hk
  have hl : Tendsto (fun y:ℝ=> (a/2)*y+(-a*x-52)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  have hlow : Tendsto (fun y:ℝ=> C*Real.exp ((a/2)*y-a*x-52)) atTop atTop := by
    have hh := (Real.tendsto_exp_atTop.comp hl).const_mul_atTop hC
    convert hh using 1
    ext y
    simp only [Function.comp_apply]
    congr 1
    congr 1
    ring
  apply tendsto_atTop_mono' atTop _ hlow
  have hlog := Real.isLittleO_pow_log_id_atTop (n:=2)
  filter_upwards [(Asymptotics.isLittleO_iff.mp hlog) (show 0<a/104 by positivity),
    eventually_ge_atTop (0:ℝ)] with y hy hy0
  have hh : (Real.log y)^2≤(a/104)*y := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log y)),abs_of_nonneg hy0,id] using hy
  have hc := Int.ceil_lt_add_one ((Real.log y)^2)
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  change (a/2)*y-a*x-52≤a*(y-x)+ -52*heatClock y
  unfold heatClock
  linarith [calc
    52*(Real.log y)^2 ≤ 52*((a/104)*y) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _=(a/2)*y := by ring]

/-- Exact source relations: n=d/a, y=x+k log(a0/a), so
6 n^4=6(d/a0)^4 exp(4(y-x)/k). No assumed asymptotics for n. -/
theorem actual_pair_schedule_count (d a0 a x k:ℝ) (hd:0<d) (ha0:0<a0) (ha:0<a)
    (hk:0<k) (y:ℝ) (hy:y=x+k*Real.log (a0/a)) :
    6*(d/a)^4=6*(d/a0)^4*Real.exp ((4/k)*(y-x)) := by
  rw [hy]
  have he : (4/k)*(x+k*Real.log (a0/a)-x)=4*Real.log (a0/a) := by
    field_simp
    ring
  rw [he,show (4:ℝ)*Real.log (a0/a)= (4:ℕ)*(Real.log (a0/a)) from rfl,
    Real.exp_nat_mul,Real.exp_log (div_pos ha0 ha)]
  field_simp

/-- With the exact common fixed physical-period cutoff relation and
y→∞, the actual whole-ket lower bound diverges along ANY such sequence.
This does not assert anything about local marked endword ratios. -/
theorem actual_schedule_norm_lower_diverges {ι:Type*} {l:Filter ι}
    (x k d a0:ℝ) (hk:0<k) (hd:0<d) (ha0:0<a0)
    (a y:ι→ℝ) (ha:∀ i,0<a i)
    (hy:∀ i,y i=x+k*Real.log (a0/a i))
    (hyinf:Tendsto y l atTop) :
    Tendsto (fun i=>6*(d/a i)^4*Real.exp (-52*heatClock (y i))) l atTop := by
  have hh := (total_lower_diverges x k (6*(d/a0)^4) hk (by positivity)).comp hyinf
  refine hh.congr fun i=>?_
  simp only [Function.comp_apply]
  rw [actual_pair_schedule_count d a0 (a i) x k hd ha0 (ha i) hk (y i) (hy i)]

/-- Sufficient relation for the actual finite upper bound to tend to
zero (not met by the full fixed-period raw ket trajectory). -/
theorem upper_budget_tends_zero {ι:Type*} {l:Filter ι} (p u:ι→ℝ)
    (h:Tendsto (fun i=>p i*Real.exp (-u i)) l (𝓝 0)) :
    Tendsto (fun i=>Real.exp (p i*Real.exp (-u i))-1) l (𝓝 0) := by
  simpa using (Real.continuous_exp.continuousAt.tendsto.comp h).sub (tendsto_const_nhds (x:=(1:ℝ)))

#print axioms heatClock_nonneg
#print axioms total_lower_diverges
#print axioms actual_pair_schedule_count
#print axioms actual_schedule_norm_lower_diverges
#print axioms upper_budget_tends_zero
end Step18Aux.Heat
