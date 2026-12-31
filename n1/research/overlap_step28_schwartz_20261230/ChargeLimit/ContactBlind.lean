import ChargeLimit.ContactLocal

/-! A joint bump whose diagonal trace lies strictly between the first
two integer slices. A dilation and a translation will separately test
the cost of a diagonal counterterm at the two ends of the regulator. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

open SchwartzKernel

namespace Blind

def axis (t : ℝ) : Paper.Space := EuclideanSpace.single 0 t

lemma axis_apply (t : ℝ) : axis t 0 = t := by simp [axis]

lemma axis_norm {t : ℝ} (ht : 0 ≤ t) : ‖axis t‖ = t := by simp [axis,abs_of_nonneg ht]

def bump : ContDiffBump (axis (1/2)) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def window : Test :=
  (bump.hasCompactSupport.comp_left (g:=fun t : ℝ => (t:ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

def seed : 𝓢(Points 2,ℂ) := Tubes.packetTest fun _ => window

lemma seed_diag (x : Paper.Space) :
    seed (fun _ => x) = (↑((bump x)^2):ℂ) := by
  change (∏ _j : Fin 2, (bump x:ℂ)) = _
  simp

lemma seed_gap {x : Paper.Space} (h : seed (fun _ => x) ≠ 0) : 0 < x 0 ∧ x 0 < 1 := by
  have hm : x ∈ Function.support bump := by
    intro hz
    rw [seed_diag,hz] at h
    simp at h
  rw [bump.support_eq,Metric.mem_ball,dist_eq_norm] at hm
  have hc := (PiLp.norm_apply_le (x - axis (1/2)) 0).trans_lt hm
  rw [PiLp.sub_apply,axis_apply,Real.norm_eq_abs] at hc
  change |x 0 - 1 / 2| < 1 / 4 at hc
  constructor <;> linarith [(abs_lt.mp hc).1,(abs_lt.mp hc).2]

theorem seed_detects : delta seed ≠ 0 := by
  have h0 : bump (axis (1/2)) ≠ 0 := by
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
    exact one_ne_zero
  have h : HasCompactSupport (fun x => bump x ^ 2) :=
    bump.hasCompactSupport.comp_left (g:=fun r : ℝ => r^2) (by simp)
  have hp : 0 < ∫ x, bump x ^ 2 := (bump.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    h (fun x => sq_nonneg _) (pow_ne_zero 2 h0)
  rw [delta_apply,trace,show (fun y : Paper.Space => seed (fun _ => y)) =
    fun y => (↑((bump y)^2):ℂ) from funext seed_diag,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

end Blind
end ChargeLimit.Contact
