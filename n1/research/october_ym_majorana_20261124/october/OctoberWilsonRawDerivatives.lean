-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Strings
import OctoberWilsonDirectionEstimate

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace OctoberRecovery
open Function Set Filter Metric YM YM.Lattice YM.Extraction YM.FullVolume
open scoped Topology BigOperators ContDiff
variable {G : Gauge} {C : Family G} {n : ℕ}

private theorem smooth_word {U : Set (Points n)} (hU : IsOpen U) {f : Points n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (l : List (MotionIndex n)) : ContDiffOn ℝ ∞ (derive f l) U := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv_of_isOpen (m:=∞) hU (by simp)).clm_apply contDiffOn_const

private def forward_axis (i : MotionIndex n) : Reach n := ⟨i,0,1,by decide⟩

private theorem squall_forward (t : ℝ) (F : Positions n → ℂ) (l : List (MotionIndex n)) :
    squall t (l.map forward_axis) F = deltas t (l.map drive) F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    ext x : 1
    simp only [List.map_cons,squall,ih,deltas,LinearMap.comp_apply,delta_at]
    simp [Reach.difference,Reach.e,Reach.axis_,forward_axis]

/-- Every fixed ordered physical derivative of the period rows converges uniformly
    on compact subsets of the full separated domain, along the original period order. -/
theorem raw_derivative_rows_meet (v : Fin n → C.book.Token)
    (spatial : ∀ (l : List (MotionIndex n)) (w : ℕ → Points n → ℂ),
      (∀ p, Cluster C .full p n (fun N => gKernel C v l N p) (w p)) → oscillation (conf n) w)
    {f : ℕ → Points n → ℂ} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (NoHit C.S p n))
    (hc : ∀ p (l : List (Reach n)), Cluster C .full p n (fun N => squall (C.S.a N) l (lifted C N p v)) (derive (f p) (l.map Reach.where_)))
    {o : Extraction.Order} {g : Points n → ℂ} (base : Meets (conf n) (fun k => f (o.per k)) g)
    (hs : ContDiffOn ℝ ∞ g (conf n))
    (l : List (MotionIndex n)) : Meets (conf n) (fun k => derive (f (o.per k)) l) (derive g l) := by
  have cl (p : ℕ) (w : List (MotionIndex n)) : Cluster C .full p n (fun N => gKernel C v w N p) (derive (f p) w) := by
    have H := hc p (w.map forward_axis)
    simp only [squall_forward,List.map_map,show Reach.where_ ∘ forward_axis = (id : MotionIndex n → MotionIndex n) from rfl,List.map_id] at H
    exact H
  induction l with
  | nil => exact base
  | cons a l ih =>
    apply directional_step (conf_open n) (Dir a) ih (osc_pull (spatial (a::l) _ (fun p => cl p (a::l))) o.per)
    · exact (smooth_word (conf_open n) hs l).differentiableOn (by simp)
    intro K hK hU
    filter_upwards [o.per.cofinal.eventually (room C.S hK)] with k hk x hx
    have hNo := (no_wrap_hit C.S (hk hx)).2 (hU hx)
    exact ⟨((smooth_word (nohitOpen C.S (o.per k) n) (hf _) l).differentiableOn (by simp) x hNo).differentiableAt ((nohitOpen ..).mem_nhds hNo),rfl⟩

end OctoberRecovery
#print axioms OctoberRecovery.raw_derivative_rows_meet
