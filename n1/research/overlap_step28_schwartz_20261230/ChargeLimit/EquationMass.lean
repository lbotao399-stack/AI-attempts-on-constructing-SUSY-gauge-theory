import ChargeLimit.EquationForce

/-! Polynomial integrands for the joint marks and the differentiated action.
Tameness holds after weighting and before the top Grassmann coefficient is taken. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O : GaugeField (N*2) → Grassmann N}

abbrev Mark (N : ℕ+) := GaugeField (N*2) → Grassmann N

def weight (O : Mark N) (U : GaugeField (N*2)) : Grassmann N :=
  (w.density U : ℂ) • O U

def raw (O : Mark N) : Mark N :=
  weight w (fun U => gaussianOn (pairForm cut U) * O U)

def loaded (O : Mark N) : Mark N :=
  raw cut w (fun U => O U * force r cut w e a U)

theorem read_raw (O : Mark N) (U : GaugeField (N*2)) :
    berezinOn (raw cut w O U) = integrand cut w O U := by
  rw [raw,weight,map_smul,smul_eq_mul,integrand]

lemma weight_tame (h : Tame O) : Tame (weight w O) := by
  have c := continuous_ofReal.comp w.continuous
  exact h.smul c.measurable (continuous_bounded c)

lemma raw_eq (O : Mark N) (U : GaugeField (N*2)) :
    raw cut w O U = (w.density U : ℂ) • (gaussianOn (masked (pairForm cut) U) * O U) := by
  by_cases h : w.density U = 0
  · simp [raw,weight,h]
  rw [masked_eq _ (w.regular U h)]
  rfl

lemma raw_tame (h : Tame O) : Tame (raw cut w O) := by
  rw [show raw cut w O = weight w _ from funext (raw_eq cut w O)]
  exact weight_tame w ((tame_gaussian (masked_entry (form_continuous cut))).mul h)

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

include hw in
theorem loaded_eq (O : Mark N) (U : GaugeField (N*2)) :
    loaded r cut w e a O U =
      slopeWeight r w e a U • (gaussianOn (masked (pairForm cut) U) * O U) +
      (w.density U : ℂ) • (gaussianOn (masked (pairForm cut) U) *
        (O U * form (masked (kernel r cut e a) U))) := by
  by_cases h : w.density U = 0
  · simp [loaded,raw,weight,h,weight_zero r e a hw h]
  rw [masked_eq _ (w.regular U h),masked_eq _ (w.regular U h),← undivided r e a hw,
    loaded,raw,weight,force,mul_add,mul_smul_comm,mul_one,mul_add,mul_smul_comm,smul_add,mul_smul]

include hw in
theorem loaded_tame (h : Tame O) : Tame (loaded r cut w e a O) := by
  have g := tame_gaussian (masked_entry (form_continuous cut))
  have d := weight_cont r e a hw
  rw [funext (loaded_eq r cut e a hw O)]
  exact ((g.mul h).smul d.measurable (continuous_bounded d)).add
    (weight_tame w (g.mul (h.mul (tame_form (kernel_cont r cut e a)))))

end ChargeLimit.Equation
