import ChargeLimit.EuclideanPhase
import ChargeLimit.ProductFourier
import ChargeLimit.ParameterIntegral

/-! Compact frequency cutoffs, the same even real function in each
slot. They allow single-field smearing on *both* sides of the time
reflection before taking the cutoff away. -/
noncomputable section
open Paper Filter MeasureTheory Complex SchwartzKernel
open scoped ContDiff SchwartzMap ComplexConjugate
namespace ChargeLimit.Tubes
open Physical Ordered

def cap : Test :=
  ((unitBump X).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (ofRealCLM.contDiff.comp (unitBump X).contDiff)

lemma cap_zero : cap 0 = 1 := by
  change ((unitBump X) 0:ℂ) = 1
  rw [(unitBump X).one_of_mem_closedBall (Metric.mem_closedBall_self (unitBump X).rIn_pos.le),
    ofReal_one]

lemma cap_neg (p : X) : cap (-p) = conj (cap p) := by
  change ((unitBump X) (-p):ℂ) = conj ((unitBump X) p:ℂ)
  rw [(unitBump X).neg,conj_ofReal]

lemma cap_compact : HasCompactSupport (⇑cap) :=
  (unitBump X).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)

variable {s : ℝ} (hs : 0 < s)

lemma scaled_cap (hs : 0 < s) :
    HasCompactSupport (fun p => cap (s • p)) := by
  have hc := dilate_compact (inv_pos.mpr hs) cap_compact
  rwa [show ⇑(dilate s⁻¹ cap) = fun p => cap (s • p) from funext fun p => by
    rw [dilate_apply (inv_pos.mpr hs),inv_inv]] at hc

lemma smooth_cut (s : ℝ) :
    ContDiff ℝ ∞ (fun a : X × X => cap (s • a.2) * exp (singlePhase a.1 a.2)) :=
  by
    have hc : ContDiff ℝ ∞ (fun a : X × X => s • a.2) := by fun_prop
    exact ((cap.smooth ⊤).comp hc).mul phase_contDiff.cexp

lemma smooth_cutAt (s : ℝ) (x : X) :
    ContDiff ℝ ∞ (fun p : X => cap (s • p) * exp (singlePhase x p)) := by
  have hc : ContDiff ℝ ∞ (fun p : X => (x,p)) := contDiff_const.prodMk contDiff_id
  have he := (smooth_cut s).comp hc
  exact he

lemma support_cutAt (hs : 0 < s) (x : X) :
    HasCompactSupport (fun p : X => cap (s • p) * exp (singlePhase x p)) := by
  have hc := (scaled_cap hs).mul_right (f':=fun p => exp (singlePhase x p))
  exact hc

def cutWave (hs : 0 < s) (x : X) : Test :=
  (support_cutAt hs x).toSchwartzMap (smooth_cutAt s x)

lemma cutWave_apply (x p : X) :
    cutWave hs x p = cap (s • p) * exp (singlePhase x p) := rfl

lemma continuous_cutWave : Continuous (cutWave hs) := by
  refine continuous_family _ (smooth_cut s) _ (cutWave_apply hs) (fun _ => ?_)
  exact ⟨_,(scaled_cap hs).isCompact,Eventually.of_forall fun x p hp =>
    (congrArg (· * exp (singlePhase x p)) (image_eq_zero_of_notMem_tsupport hp)).trans
      (zero_mul _)⟩

variable {f : Test}

lemma compact_cutWave (hf : HasCompactSupport (⇑f)) :
    CompactTests (fun x => f x • cutWave hs x) :=
  ⟨f.continuous.smul (continuous_cutWave hs),hf.smul_right (f':=cutWave hs)⟩

def integralWave (hs : 0 < s) (hf : HasCompactSupport (⇑f)) : Test :=
  ((compact_cutWave hs hf).tests volume).integral

lemma integralWave_apply (hf : HasCompactSupport (⇑f)) (p : X) :
    integralWave hs hf p = ∫ x, f x * (cap (s • p) * exp (singlePhase x p)) := rfl

end ChargeLimit.Tubes
