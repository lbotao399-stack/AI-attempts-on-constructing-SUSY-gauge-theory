import ChargeLimit.ForceJoint
import ChargeLimit.PushZero

/-! A bound for the actual pushed density derivative at every coarse
field. No positive lower bound on conditional mass or Pfaffian is needed. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Push (fill)
open Equation (Mark)
variable {c : SU2 → ℝ} {O : Mark N}

theorem conditional (K : Collar c) (r : Bool) (l : Edge N) (a : Fin 3)
    (β : ℝ) (ho : Tame O) (φ : Grassmann N →ₗ[ℂ] ℂ) (V : GaugeField N) :
    ‖φ (Push.D r (wilsonFamily N β K.valid) l a O V)‖^2 ≤
      Push.mass (wilsonFamily N β K.valid) V *
      (costSq K β * ∫ H, envelope (Equation.spot r l) β c (fill false H V) *
        ‖φ (O (fill false H V))‖^2 ∂gaugeMeasure (N*2)) := by
  have hd := Push.hit_tame (w:=wilsonFamily N β K.valid) r l a (wilson_smooth β K.valid) ho
  rw [Push.D,Push.mean_coeff hd false]
  simp only [Push.hit,map_smul,smul_eq_mul,wilson]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  have j := joint (μ:=gaugeMeasure (N*2)) K r (Equation.spot r l) a β
    (Push.section_cont false V) (tame_const (X:=GaugeField (N*2)) (1:ℂ))
    (Push.on_section (ho.map φ) false V)
  simpa only [mul_one,norm_one,one_pow,Complex.ofReal_re] using! j

end ChargeLimit.Force
