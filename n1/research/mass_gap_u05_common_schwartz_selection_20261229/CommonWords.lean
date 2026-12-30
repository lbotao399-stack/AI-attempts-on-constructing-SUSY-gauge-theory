import XuGap.CommonFieldsInput
import XuGap.CommonTerms
import XuGap.ActualU1FiniteWellDefined

/-!
# Integrability and linearity of the actual normalized expectation

Apply U01 to each fixed word after multiplication by the gauge
density. Only the weighted word needs to be continuous. In particular
there is no claim that the spectral sign extends continuously off
the admitted set.
-/

noncomputable section
open LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.CommonOS

variable {n : ℕ} [NeZero n] (β m : ℝ)

theorem constant_read (v : Obs n) :
    Continuous (fun U : Config n => (gaugeDensity β U : ℂ) * berezin U m v) := by
  simp only [berezin,LinearMap.comp_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,Finset.mul_sum]
  apply continuous_finset_sum
  intro l _
  simp only [smul_eq_mul]
  simp_rw [mul_left_comm (gaugeDensity β _ : ℂ)]
  exact continuous_const.mul (actual_weighted_word_continuous β m _
    (fun _ => fun j i => if i = l.toList.get j then 1 else 0)
    continuous_const (actual_slack_admitted β))

theorem weighted_read {f : Config n → Obs n} (hf : Expansion f) :
    Continuous (fun U => (gaugeDensity β U : ℂ) * berezin U m (f U)) :=
  Expansion.read (T := fun U => (gaugeDensity β U : ℂ) • berezin U m) (constant_read β m) hf

theorem read_integrable {f : Config n → Obs n} (hf : Expansion f) :
    Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (f U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (weighted_read β m hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem read_add {f g : Config n → Obs n} (hf : Expansion f) (hg : Expansion g) :
    expect β m (fun U => f U + g U) = expect β m f + expect β m g := by
  simp only [expect,map_add,mul_add]
  rw [integral_add (read_integrable β m hf) (read_integrable β m hg),add_div]

theorem read_sub {f g : Config n → Obs n} (hf : Expansion f) (hg : Expansion g) :
    expect β m (fun U => f U - g U) = expect β m f - expect β m g := by
  simp only [expect,map_sub,mul_sub]
  rw [integral_sub (read_integrable β m hf) (read_integrable β m hg),sub_div]

theorem read_scale (f : Config n → Obs n) (c : ℂ) :
    expect β m (fun U => c • f U) = c • expect β m f := by
  simp only [expect,map_smul,smul_eq_mul]
  simp_rw [mul_left_comm (gaugeDensity β _ : ℂ)]
  rw [integral_const_mul,mul_div_assoc]

#print axioms XuGap.CommonOS.constant_read
#print axioms XuGap.CommonOS.weighted_read
#print axioms XuGap.CommonOS.read_integrable
#print axioms XuGap.CommonOS.read_add
#print axioms XuGap.CommonOS.read_sub
#print axioms XuGap.CommonOS.read_scale

end XuGap.CommonOS
