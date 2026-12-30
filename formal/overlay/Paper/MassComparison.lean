import Paper.ChiralBound
import Paper.Physical
import Paper.Variation

/-! # Mass comparison in the presence of arbitrary gauge events

For k distinct site and chirality labels the massless numerator is
bounded by a positive-mass vacuum integral with exactly the same event.
The partition function in the denominator remains the massless one. -/

namespace Paper.PairFlip
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} {k : ℕ} {c : SU2 → ℝ}
variable (x : Fin k → Lattice N × Bool) (hx : Function.Injective x)

def test (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun j => latticeField (x j).1 U (.bilinear (x j).2)).prod

lemma tame_test (H : GaugeField (N*2) → ℝ) (h : Measurable H)
    (u : ∀ U, 0 ≤ H U) (v : ∀ U, H U ≤ 1) :
    Tame (fun U => (H U : ℂ) • test x U) := by
  let X := test x (trivialField (N*2))
  change Tame (fun U => (H U : ℂ) • X)
  intro φ
  simp only [map_smul,smul_eq_mul]
  refine ⟨(Complex.continuous_ofReal.measurable.comp h).mul measurable_const, ‖φ X‖, fun U => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (u U)]
  exact mul_le_of_le_one_left (norm_nonneg _) (v U)

include hx

theorem integrated (β : ℝ) (hc : IsCutoff c)
    (H : GaugeField (N*2) → ℝ) (h : Measurable H)
    (u : ∀ U, 0 ≤ H U) (v : ∀ U, H U ≤ 1)
    {m : ℝ} (hm : 0 ≤ m) :
    let w := wilsonFamily N β hc
    let cut := opposite N
    let E := expectation β c (fun U => (H U : ℂ) • test x U)
    0 ≤ E ∧ (m:ℂ)^k * E ≤ (2:ℂ)^k * functional w cut m 0 (fun U => H U) /
      functional w cut 0 0 (fun _ => 1) := by
  intro w cut E
  let F := fun U => (H U : ℂ) • test x U
  let f := fun U => integrand cut w F U / massIntegral N
  let g := fun U => (w.density U : ℂ) * (H U : ℂ) * gluinoIntegral cut (fermionLinks U) m 0
  have fi : Integrable f (gaugeMeasure (N*2)) :=
    (integrand_integrable cut w (tame_test x H h u v)).div_const _
  have gi : Integrable g (gaugeMeasure (N*2)) := by
    have t := (functional_integrable w cut m 0 (fun _ => 1) continuous_const).bdd_mul
      (f:=fun U => (H U:ℂ)) (c:=1)
      (Complex.continuous_ofReal.measurable.comp h).aestronglyMeasurable
      (ae_of_all _ fun U => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (u U)]
        exact v U)
    exact t.congr (ae_of_all _ fun U => by simp only [g,mul_one,mul_left_comm,mul_assoc])
  have a (U) : 0 ≤ f U ∧ (m:ℂ)^k * f U ≤ (2:ℂ)^k * g U := by
    have t : f U = (w.density U : ℂ) * (H U : ℂ) * reading cut (fermionLinks U) x U := by
      simp only [f,F,integrand,mul_smul_comm,map_smul,smul_eq_mul,reading,test,
        mul_div_assoc,mul_assoc]
      rfl
    rw [t]
    by_cases z : w.density U=0
    · simp [z,g]
    have r := w.regular U z
    have d : 0 ≤ (w.density U : ℂ) * (H U : ℂ) :=
      mul_nonneg (by exact_mod_cast w.nonneg U) (by exact_mod_cast u U)
    refine ⟨mul_nonneg d (weight _ _ r x hx U),?_⟩
    unfold g
    rw [mul_left_comm ((m:ℂ)^k),mul_left_comm ((2:ℂ)^k)]
    exact mul_le_mul_of_nonneg_left (massive _ _ r x hx U hm) d
  have den := (finite_functional cut w).2.2.2.1
  have eq : E = (∫ U, f U ∂gaugeMeasure (N*2)) / functional w cut 0 0 (fun _ => 1) := by
    rw [show E = expectation β c F from rfl,expectation,partition_function β hc,
      div_mul_eq_div_div_swap]
    unfold f
    rw [integral_div]
    rfl
  rw [eq,← mul_div_assoc]
  refine ⟨div_nonneg (integral_nonneg fun U => (a U).1) den.le,
    div_le_div_of_nonneg_right ?_ den.le⟩
  have b := integral_mono (fi.const_mul ((m:ℂ)^k)) (gi.const_mul ((2:ℂ)^k))
    (fun U => (a U).2)
  rw [integral_const_mul,integral_const_mul] at b
  exact b

end
end Paper.PairFlip
