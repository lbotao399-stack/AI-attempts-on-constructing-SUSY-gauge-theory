import XuGap.AnalyticPolarity
import XuGap.MovingCollar

/-!
# Local regularity on admissible links, including singular Dirac operators

The Wilson kernel uses all four seam signs. The norm gap is a gap for the
Wilson sign calculation only. No gap for the massless overlap is needed.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
variable {n : ℕ} [NeZero n] {U : ℝ × X → Config n}
open ActualU1AdmittedPolarityU01

theorem moving_adjoint {u : ℝ × X → SU2} (h : PathC1 (fun z => fundamental (u z)) p)
    (a b : Fin 3) : PathC1 (fun z => adjColor (u z) a b) p := by
  unfold adjColor
  exact (pathC1_const _).mul
    ((((pathC1_const _).mul h).mul (pathC1_const _)).mul h.star).traceReal

theorem LinkRegular.hop (h : LinkRegular U) (i : Fin 4) :
    PathC1 (fun z => shift (U z) i) p := by
  apply pathC1_matrix
  intro a b
  unfold shift
  exact pathC1_ite _ ((pathC1_const _).mul
    (moving_adjoint (u := fun z => U z (a.1,i)) (h p _) _ _).complex) (pathC1_const _)

theorem LinkRegular.lap (h : LinkRegular U) (i : Fin 4) :
    PathC1 (fun z => wilsonLap (U z) i) p :=
  (pathC1_const (1 : Op n)).sub ((pathC1_const (1/2 : ℂ)).smul
    ((h.hop i).add (h.hop i).star))

theorem LinkRegular.diff (h : LinkRegular U) (i : Fin 4) :
    PathC1 (fun z => wilsonDiff (U z) i) p :=
  (pathC1_const (1/2 : ℂ)).smul ((h.hop i).sub (h.hop i).star)

theorem LinkRegular.kernel (h : LinkRegular U) :
    PathC1 (fun z => wilsonH (U z)) p := by
  unfold wilsonH wilsonX
  refine (pathC1_const _).mul ((pathC1_const _).add (pathC1_sum _ (fun i _ => ?_)))
  exact (h.lap i).add ((pathC1_const _).mul (h.diff i))

def signBall {n : ℕ} [NeZero n] (U : Config n) : Prop := ‖slack (wilsonH U)‖ < 1

theorem LinkRegular.dirac (h : LinkRegular U) (hw : signBall (U p)) :
    PathC1 (fun z => overlap (U z)) p :=
  (pathC1_const (1/2 : ℂ)).smul ((pathC1_const (1 : Op n)).add
    ((pathC1_const chir).mul (h.kernel.viaPolarity hw)))

theorem LinkRegular.form (h : LinkRegular U) (hw : signBall (U p)) (m : ℝ) :
    PathC1 (fun z => majoranaMatrix (U z) m) p :=
  (pathC1_const charge).mul ((pathC1_const ((m:ℂ) • (1 : Op n))).add
    ((pathC1_const ((1-m:ℝ):ℂ)).smul (h.dirac hw)))

theorem active_signBall (β : ℝ) (V : Config n) (hv : gaugeDensity β V ≠ 0) :
    signBall V :=
  (actual_slack_admitted β V hv).trans_lt (by norm_num)

theorem LinkRegular.vanish_off (h : LinkRegular U) (β : ℝ) (hw : ¬ signBall (U p)) :
    ∀ᶠ q in 𝓝 p, gaugeDensity β (U q) = 0 := by
  have hgt : (1023:ℝ)/1024 < ‖slack (wilsonH (U p))‖ :=
    lt_of_lt_of_le (by norm_num : (1023:ℝ)/1024 < 1) (le_of_not_gt hw)
  have hc := (h.kernel (p := p)).viaSlack.value.norm
  filter_upwards [hc.eventually (lt_mem_nhds hgt)] with q hq
  by_contra hh
  exact (not_lt_of_ge (actual_slack_admitted β (U q) hh)) hq

end XuGap

#print axioms XuGap.moving_adjoint
#print axioms XuGap.LinkRegular.hop
#print axioms XuGap.LinkRegular.lap
#print axioms XuGap.LinkRegular.diff
#print axioms XuGap.LinkRegular.kernel
#print axioms XuGap.LinkRegular.dirac
#print axioms XuGap.LinkRegular.form
#print axioms XuGap.active_signBall
#print axioms XuGap.LinkRegular.vanish_off
