import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace XuGap.ActualProbeInterface851
open MeasureTheory
noncomputable section
variable {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
/-- This binds the new Q=ν/2 fixed-stop event to the exact finite integer atom
list required at the SAME positive probe in criterion #1963. The witnessing
atom need not be fixed across cutoffs. -/
theorem actual_Q_window_to_1963_list (Q:Ω→ℝ)(ν:Ω→ℤ)(K:ℕ)
    (hQ:∀ x,Q x=(ν x:ℝ)/2)
    (hWindow:(1/2:ℝ)≤μ.real {x | |Q x|<(K:ℝ)}):
    (1/2:ℝ)≤μ.real {x | ν x∈Finset.Icc (-(2*(K:ℤ))) (2*(K:ℤ))}:=by
  apply hWindow.trans
  apply measureReal_mono (h₂ := measure_ne_top μ _)
  intro x hx
  change |Q x|<(K:ℝ) at hx
  rw [hQ x,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hx
  have hh : |(ν x:ℝ)|<2*(K:ℝ):=by linarith [(div_lt_iff₀ (show (0:ℝ)<2 by norm_num)).1 hx]
  have hh' := abs_le.mp hh.le
  change ν x∈Finset.Icc (-(2*(K:ℤ))) (2*(K:ℤ))
  apply Finset.mem_Icc.mpr
  exact ⟨by exact_mod_cast hh'.1,by exact_mod_cast hh'.2⟩

theorem actual_1963_list_card (K:ℕ):
    (Finset.Icc (-(2*(K:ℤ))) (2*(K:ℤ))).card=4*K+1:=by
  rw [Int.card_Icc]
  omega

/-- Same physical a and beta at both source evaluations. This is the exact
conversion of the two mass radii, not an independent fit. -/
theorem actual_same_probe_mass_ratio (a β κ ρ:ℝ)
    (ha:a≠0)(hβ:β≠0)(hκ:κ≠0):
    ((a*ρ)/(a*(κ/β)))^2=(β*ρ/κ)^2:=by
  field_simp

theorem actual_global_index_term_from_probe_scale (a β κ ρ V C:ℝ)
    (ha:a≠0)(hρ:ρ≠0)(hκ:κ≠0)
    (hV:V≤C*(β*ρ/κ)^2):
    a^2/(2*(a*ρ)^2)*V≤(C/(2*κ^2))*β^2:=by
  calc
    _≤a^2/(2*(a*ρ)^2)*(C*(β*ρ/κ)^2):=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _=_:=by field_simp [ha,hρ,hκ]
end
end XuGap.ActualProbeInterface851
#print axioms XuGap.ActualProbeInterface851.actual_Q_window_to_1963_list
#print axioms XuGap.ActualProbeInterface851.actual_1963_list_card
#print axioms XuGap.ActualProbeInterface851.actual_same_probe_mass_ratio
#print axioms XuGap.ActualProbeInterface851.actual_global_index_term_from_probe_scale
