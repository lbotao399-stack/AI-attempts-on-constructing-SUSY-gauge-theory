import ChargeLimit.GHStencil
import ChargeLimit.GHStrip
import ChargeLimit.GHMesh

/-! The subtracted constant-field coefficient has an integrable tail in grid units and a continuous radial limit even at the zero label. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m R : ℝ} {p : Base}
open FiniteScreen (period_pos real_top mesh_limit eventually_four)
open FiniteDet (corner)
open Screening (quad Sites)
open RealWave (energy uniform waves)

def correction (i : Fin 4) (m h : ℝ) (x : Space) :=
  quad (profile i h m x) - stencil (profile i h m x) 1

lemma correction_cont (i : Fin 4) (hm : m ≠ 0) (x : Space) :
    ContinuousAt (fun h => correction i m h x) 0 := by
  have hv (s : ℝ) : ContinuousAt (fun h => profile i h m x s) 0 :=
    (profile_s i (r:=0) (s:=s) (u:=x) (Or.inl hm) fun _ => Or.inl hm).continuousAt.comp
      (f:=fun h => ((h,m,x),s)) (by fun_prop)
  have hd : ContinuousAt (fun h => iteratedDeriv 2 (profile i h m x) 0) 0 :=
    (iterate_s (profile_s i (r:=0) (s:=0) (u:=x) (Or.inl hm) fun _ => Or.inl hm) 2).continuousAt.comp
      (f:=fun h => ((h,m,x),0)) (by fun_prop)
  have he (s : ℝ) : ContinuousAt (fun h => Screening.even (profile i h m x) s) 0 :=
    (((hv s).add (hv (-s))).div_const 2).sub (hv 0)
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ] at hd
  exact (hd.const_smul (1/2:ℝ)).sub (((continuousAt_const.mul (he 1)).sub (he _)).div_const _)

lemma normalized (hr : 0 < r) (hm : 0 < m) (i : Fin 4) (x : Space) :
    correction i m h x = quad (profile i (h*r) (m/r) (r⁻¹ • x)) * (r⁻¹)^2 -
      stencil (profile i (h*r) (m/r) (r⁻¹ • x)) r⁻¹ := by
  have ht (s : ℝ) := profile_scale (MeshLimit.change hr m h) (div_pos hm hr).ne' i
    (r⁻¹ • x) (r⁻¹*s)
  simp only [MeshLimit.change,smul_inv_smul₀ hr.ne',mul_inv_cancel_left₀ hr.ne'] at ht
  have he := funext ht
  rw [correction,he,quad_mul]
  simp only [stencil,Screening.even,mul_one,mul_zero,mul_neg]
  rw [mul_comm r⁻¹ 2,mul_comm (_^2)]

end ChargeLimit.VectorLoop.Holonomy
