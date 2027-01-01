import ChargeLimit.FSGrid
import ChargeLimit.FSDifference

/-! Convergence on every fixed half-integer mode, including its two genuine shifted neighbors. -/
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
open Infrared (model dir Allowed)

lemma allowed_zero (n : 4 ≤ N.val) (k : Lattice N) (j : Fin 4) :
    Allowed j 0 (omega k) (ratio k) := by
  intro s hs
  have hv := Infrared.allowed n k j s hs
  refine ⟨⟨le_rfl,by positivity⟩,hv.2.1,hv.2.2.1,?_,hv.2.2.2.2.1,?_⟩
  · rw [zero_mul,abs_zero]; positivity
  intro a
  rw [zero_mul,abs_zero]; positivity

lemma fixed_curve (n : 4 ≤ N.val) (k : Lattice N) (i j : Fin 4) (hs : |s| ≤ ratio k) :
    ContinuousAt (fun r => curve i j r (omega k) s) 0 :=
  (Infrared.regular i (allowed_zero n k j s hs)).continuousAt.comp
    (f:=fun r : ℝ => (r,omega k,s)) (by fun_prop)

lemma fixed_wave (n : 4 ≤ N.val) (k : Lattice N) (i j : Fin 4) :
    ContinuousAt (fun r => wave i j r (index k)) 0 := by
  have ht := (Infrared.ratio_pos k).le
  have hp := fixed_curve n k i j (s:=ratio k) (by rw [abs_of_nonneg ht])
  have hm := fixed_curve n k i j (s:=-ratio k) (by rw [abs_neg,abs_of_nonneg ht])
  have h₀ := fixed_curve n k i j (s:=0) (by simpa using ht)
  exact ((hp.add hm).div_const 2).sub h₀

lemma fixed_curvature (n : 4 ≤ N.val) (k : Lattice N) (i j : Fin 4) :
    ContinuousAt (fun r => curvature i j r (omega k)) 0 := by
  have ht := allowed_zero n k j 0 (by simpa using (Infrared.ratio_pos k).le)
  have hs := Infrared.dir_smooth (Infrared.dir_smooth (Infrared.regular i ht))
  exact (hs.continuousAt.comp (f:=fun r : ℝ => (r,omega k,(0:ℝ))) (by fun_prop)).div_const 2

lemma fixed_discrete (x : Space) (i j : Fin 4) :
    ContinuousAt (fun r => discrete i j r (center x)) 0 := by
  obtain ⟨N,n,k,hk⟩ := center_data x
  rw [center_eq hk]
  have h₁ := (fixed_wave n k i j).sub (fixed_wave n k i i)
  have h₂ := (fixed_curvature n k i j).sub (fixed_curvature n k i i)
  exact (continuousAt_const.mul h₁).sub (continuousAt_const.mul (h₂.sub continuousAt_const))

end ChargeLimit.FiniteScreen
