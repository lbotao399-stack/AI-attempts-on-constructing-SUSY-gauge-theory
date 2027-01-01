import ChargeLimit.LaplaceAction

/-! Compare the uncut Gaussian integral at inverse temperatures beta and beta/4. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

def heat (β : ℝ) (F : Links (Free N)) := Real.exp (-β * action 1 F)

def bulk (N : ℕ+) (β : ℝ) := ∫ F, heat β F ∂law (Free N)

lemma heat_cont (β : ℝ) (N : ℕ+) : Continuous (heat (N:=N) β) :=
  (continuous_const.mul (action_cont _)).rexp

lemma heat_int (β : ℝ) (N : ℕ+) : Integrable (heat (N:=N) β) (law (Free N)) :=
  (heat_cont β N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma heat_le (hb : 0 ≤ β) (F : Links (Free N)) : heat β F ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (nonneg _ _))

lemma bulk_le (N : ℕ+) (hb : 0 ≤ β) : bulk N β ≤ 1 := by
  simpa [bulk] using integral_mono (heat_int β N) (integrable_const 1) (heat_le hb)

def scale (N : ℕ+) : ℝ := 2 * 5 ^ dim (Free N)

def radius (N : ℕ+) : ℝ := 256 * scale N + 1

lemma scale_pos (N : ℕ+) : 0 < scale N := by unfold scale; positivity

lemma radius_pos (N : ℕ+) : 0 < radius N := by
  have := scale_pos N
  unfold radius
  positivity

theorem outside {F : Links (Free N)} (hb : 0 < β) (hr : 0 < r) (hs : β * r^2 = 1)
    (h : F ∉ cap 1 (radius N * r)) : 2 * scale N ≤ β * action 1 F := by
  rw [cap_one (mul_pos (radius_pos N) hr)] at h
  push Not at h
  obtain ⟨e,he⟩ := h
  have hsq := (pow_le_pow_left₀ (mul_pos (radius_pos N) hr).le he 2).trans (lower F e)
  have hh : radius N ^ 2 ≤ 128 * (β * action 1 F) := by
    rw [mul_pow] at hsq
    calc
      _ = β * (radius N ^ 2 * r^2) := by rw [mul_left_comm,hs,mul_one]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsq hb.le).trans_eq (by ring)
  unfold radius at hh
  nlinarith [scale_pos N]

theorem split (N : ℕ+) (hb : 0 < β) (hr : 0 < r) (hs : β * r^2 = 1) :
    bulk N β ≤ volumeAt (Free N) (radius N*r) + Real.exp (-scale N) * bulk N (β/4) := by
  let T : Set (Links (Free N)) := cap 1 (radius N*r)
  have hm : MeasurableSet T := cap_measurable _ _
  have hi : Integrable (T.indicator (fun _ => (1:ℝ))) (law (Free N)) :=
    (integrable_const _).indicator hm
  have hj := (heat_int (β/4) N).const_mul (Real.exp (-scale N))
  have he (F : Links (Free N)) : heat β F ≤
      T.indicator (fun _ => (1:ℝ)) F + Real.exp (-scale N) * heat (β/4) F := by
    by_cases h : F ∈ T
    · rw [indicator_of_mem h]
      exact (heat_le hb.le F).trans (le_add_of_nonneg_right
        (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    rw [indicator_of_notMem h,zero_add,heat,heat,← Real.exp_add,Real.exp_le_exp]
    linarith [outside hb hr hs h,scale_pos N]
  have h := integral_mono (heat_int β N) (hi.add hj) he
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_indicator_const _ hm,smul_eq_mul,mul_one,
    integral_const_mul] at h
  exact h

end ChargeLimit.Laplace
