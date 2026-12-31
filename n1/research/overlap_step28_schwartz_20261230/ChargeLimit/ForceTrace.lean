import ChargeLimit.EquationAdjoint

/-! Trace and Pauli estimates in the operator norm used by IsCutoff.
Curvature is measured in literal fine units and the additive energy is retained. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def tr (g : SU2) := (trace g.val).re
def energy (g : SU2) := 1 - tr g / 2
def chord (g : SU2) := ‖g.val - 1‖

lemma diag (A : Two) (i : Fin 2) : ‖A i i‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (PiLp.single (β:=fun _ : Fin 2 => ℂ) 2 i (1:ℂ))
  rw [PiLp.norm_single,norm_one,mul_one] at h
  have k := PiLp.norm_apply_le (WithLp.toLp 2 (A.mulVec (PiLp.single (β:=fun _ : Fin 2 => ℂ) 2 i (1:ℂ)).ofLp)) i
  exact (show ‖A i i‖ = _ from by simp).le.trans (k.trans h)

lemma trace_est (A : Two) : |(trace A).re| ≤ 2 * ‖A‖ := by
  rw [trace_fin_two,Complex.add_re]
  refine (abs_add_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add ((Complex.abs_re_le_norm _).trans (diag A 0))
    ((Complex.abs_re_le_norm _).trans (diag A 1))

lemma norm_group (g : SU2) : ‖g.val‖ = 1 :=
  CStarRing.norm_of_mem_unitary (mem_specialUnitaryGroup_iff.mp g.property).1

lemma tr_bound (g : SU2) : |tr g| ≤ 2 := by
  simpa only [tr,norm_group,mul_one] using trace_est g.val

lemma energy_eq (g : SU2) : 2 * energy g = chord g ^ 2 := by
  rw [chord,size_trace,abs_of_nonneg (show 0 ≤ 2 - (trace g.val).re from sub_nonneg.mpr (le_of_abs_le (tr_bound g)))]
  unfold energy tr
  ring

lemma chord_bound (g : SU2) : chord g ≤ 2 := by
  exact (norm_sub_le _ _).trans (by norm_num [norm_group])

lemma tr_cycle (g h : SU2) : tr (g * h) = tr (h * g) :=
  congrArg Complex.re (trace_mul_comm g.val h.val)

lemma chord_cycle (g h : SU2) : chord (g * h) = chord (h * g) := by
  have k : chord (g*h)^2 = chord (h*g)^2 := by
    rw [← energy_eq,← energy_eq,energy,energy,tr_cycle]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp k

def component (a : Fin 3) (g : SU2) :=
  (trace ((Complex.I • pauli a) * g.val)).re

lemma pauli_unit (a : Fin 3) : ‖pauli a‖ = 1 :=
  CStarRing.norm_of_mem_unitary (by constructor <;> rw [pauli_adjoint,pauli_sq])

theorem component_bound (a : Fin 3) (g : SU2) :
    |component a g| ≤ 2 * chord g := by
  let X := Complex.I • pauli a
  have h : trace X = 0 := by
    have z : trace (pauli a) = 0 := by fin_cases a <;> simp [trace_fin_two,pauli]
    simp [X,trace_smul,z]
  have e : ‖X‖ = 1 := by rw [norm_smul,Complex.norm_I,pauli_unit,one_mul]
  have k := trace_est (X * (g.val-1))
  rw [mul_sub,mul_one,trace_sub,h,sub_zero] at k
  have q := norm_mul_le X (g.val - 1)
  rw [e,one_mul,mul_sub,mul_one] at q
  unfold component chord
  exact k.trans (mul_le_mul_of_nonneg_left q (by norm_num))

end ChargeLimit.Force
