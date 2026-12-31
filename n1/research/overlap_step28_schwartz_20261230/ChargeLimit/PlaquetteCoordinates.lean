import ChargeLimit.HaarWeight
import ChargeLimit.ContactPlaquette

/-! Real Pauli coordinates of a retained SU(2) plaquette. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

def component (g : SU2) (b : Fin 3) : ℝ :=
  ![(g.val 0 1).im,(g.val 0 1).re,(g.val 0 0).im] b

lemma component_cont (b : Fin 3) : Continuous (fun g : SU2 => component g b) := by
  have h (i j : Fin 2) : Continuous (fun g : SU2 => g.val i j) :=
    continuous_subtype_val.matrix_elem i j
  fin_cases b
  · exact Complex.continuous_im.comp (h 0 1)
  · exact Complex.continuous_re.comp (h 0 1)
  exact Complex.continuous_im.comp (h 0 0)

lemma component_formula (g : SU2) (b : Fin 3) :
    Matrix.trace (pauli b * g.val) / (2 * Complex.I) = (component g b : ℂ) := by
  rw [div_eq_iff (by exact mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  obtain ⟨h₁,h₂⟩ := quaternion_su g
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂]
  fin_cases b <;> apply Complex.ext <;> simp [component,pauli] <;> ring

lemma component_one (b : Fin 3) : component 1 b = 0 := by
  fin_cases b <;> simp [component]

lemma component_arc (t : ℝ) : component (arc 0 t) 0 = Real.sin t := by
  simp [component,arc,pauli,-Complex.ofReal_cos,-Complex.ofReal_sin]

lemma component_sq (g : SU2) : ∑ b, (component g b)^2 = energy g := by
  have h := energy_formula g
  simp only [component_formula] at h
  exact_mod_cast h

def flux (p : Square N) (b : Fin 3) (X : Retained N) := component (X.2 p) b

lemma flux_cont (p : Square N) (b : Fin 3) : Continuous (flux p b) :=
  (component_cont b).comp ((continuous_apply p).comp continuous_snd)

lemma strength_eq (U : GaugeField (N*2)) (p : Square N) (b : Fin 3) :
    fieldStrength U p.1 p.2.val.1 p.2.val.2 b = (flux p b (retain U) : ℂ) :=
  component_formula _ _

end ChargeLimit.Plaquette
