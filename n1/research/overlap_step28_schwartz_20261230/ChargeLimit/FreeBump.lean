import ChargeLimit.FreeProfile

/-! One explicit unit-integral test close to −e₃/4. -/
noncomputable section
open Paper MeasureTheory Metric
namespace ChargeLimit.Free
open Tubes Physical

def center : X := tick (-(1/4))

def bump : ContDiffBump center where
  rIn := 1/32
  rOut := 1/16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def sample : Test :=
  (bump.hasCompactSupport_normed (μ:=volume) |>.comp_left
    (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bump.contDiff_normed (μ:=volume)))

lemma sample_apply (x : X) : sample x = (bump.normed volume x:ℂ) := rfl

lemma sample_integral : (∫ x, sample x) = 1 := by
  simp only [sample_apply,integral_complex_ofReal,ContDiffBump.integral_normed,Complex.ofReal_one]

lemma sample_support : tsupport sample ⊆ closedBall center (1/16) := by
  have he : tsupport sample ⊆ tsupport (bump.normed volume) := by
    apply closure_mono
    intro y hy
    change sample y ≠ 0 at hy
    rw [sample_apply] at hy
    exact show bump.normed volume y ≠ 0 by exact_mod_cast hy
  rw [bump.tsupport_normed_eq] at he
  exact he

theorem sample_probe : Probe sample := by
  have hp : HasCompactSupport (⇑sample) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sample_support
  have ht (x : X) (hx : x ∈ tsupport sample) : x 3 < 0 := by
    have hb := mem_closedBall.mp (sample_support hx)
    rw [dist_eq_norm] at hb
    have hh := (le_abs_self _).trans ((time_le (x-center)).trans hb)
    rw [PiLp.sub_apply,center,tick_time] at hh
    linarith
  refine ⟨⟨hp,ht⟩,fun x => rfl,fun x => bump.nonneg_normed _,?_⟩
  by_contra! h
  have he := sample_integral
  simp [h] at he

end ChargeLimit.Free
