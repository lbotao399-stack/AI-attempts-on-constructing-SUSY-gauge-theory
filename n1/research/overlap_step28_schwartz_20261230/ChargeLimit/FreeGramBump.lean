import ChargeLimit.FreeGramDiag

/-! Smooth negative-time probes in arbitrarily small balls about a fixed center. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

open Metric Physical

def center : Space := tick (-(1/2))

lemma separation : Born.sep (theta center,center) = pole := by
  change center - reverseTime center = pole
  ext i
  by_cases h : i = 3 <;> norm_num [center,pole,tick,reverseTime,h]

lemma small (r : ℝ) (hr : 0 < r) (hs : r ≤ 1/4) :
    ∃ g : Test, Free.Probe g ∧ (∫ y, g y) = 1 ∧ tsupport g ⊆ closedBall center r := by
  let w : ContDiffBump center :=
    ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let u : Test :=
    (w.hasCompactSupport_normed (μ:=volume) |>.comp_left
      (g:=Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (w.contDiff_normed (μ:=volume)))
  have hu (y : Space) : u y = (w.normed volume y:ℂ) := rfl
  have hn : (∫ y, u y) = 1 := by
    simp only [hu,integral_complex_ofReal,ContDiffBump.integral_normed,Complex.ofReal_one]
  have hk : tsupport u ⊆ closedBall center r := by
    have he : tsupport u ⊆ tsupport (w.normed volume) := by
      apply closure_mono
      intro y hy
      change u y ≠ 0 at hy
      rw [hu] at hy
      exact show w.normed volume y ≠ 0 by exact_mod_cast hy
    rw [w.tsupport_normed_eq] at he
    exact he
  have hp : HasCompactSupport (⇑u) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hk
  have ht (y : Space) (hy : y ∈ tsupport u) : y 3 < 0 := by
    have hb := mem_closedBall.mp (hk hy)
    rw [dist_eq_norm] at hb
    have hh := (le_abs_self _).trans ((time_le (y-center)).trans hb)
    rw [PiLp.sub_apply,center,tick_time] at hh
    linarith
  refine ⟨u,⟨⟨hp,ht⟩,fun _ => rfl,fun _ => w.nonneg_normed _,?_⟩,hn,hk⟩
  by_contra! h
  simp [h] at hn

end ChargeLimit.FreeGram
