import ChargeLimit.ForceRare
import ChargeLimit.ForceFlags
import ChargeLimit.ForceFiber

/-! An arbitrary set of true failed coarse plaquettes is visible on
every section. The action discount survives the actual conditional integral. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Push (fill)
open Equation (Mark)
variable {c : SU2 → ℝ} {O : Mark N}

open Haar (Square)

def mass (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  ∫ H, weight β c (fill false H V) ∂gaugeMeasure (N*2)

def second (e : Edge (N*2)) (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N)
    (O : Mark N) (φ : Grassmann N →ₗ[ℂ] ℂ) :=
  ∫ H, upper e β c (fill false H V) * ‖φ (O (fill false H V))‖^2 ∂gaugeMeasure (N*2)

theorem conditional_hard (K : Collar c) (r : Bool) (l : Edge N) (a : Fin 3)
    (γ : ℝ) (ho : Tame O) (φ : Grassmann N →ₗ[ℂ] ℂ) (V : GaugeField N)
    (B : Finset (Square N)) {β δ : ℝ} (hb : β ≤ γ) (hδ : 0 ≤ δ) (hh : hard B V δ) :
    ‖shift N γ * φ (Push.D r (wilsonFamily N γ K.valid) l a O V)‖^2 ≤
      mass β c V * ((Real.exp (-2 * (γ-β) * (B.card * δ^2/8)) * costSq K γ) *
        second (Equation.spot r l) β c V O φ) := by
  have hd := Push.hit_tame (w:=wilsonFamily N γ K.valid) r l a (wilson_smooth γ K.valid) ho
  rw [Push.D,Push.mean_coeff hd false,← integral_const_mul]
  simp only [Push.hit,map_smul,smul_eq_mul,wilson,← mul_assoc (shift N γ)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  have j := rare (μ:=gaugeMeasure (N*2)) (L:=B.card * δ^2/8) K r (Equation.spot r l)
    a γ hb (Push.section_cont false V) (tame_const (X:=GaugeField (N*2)) (1:ℂ))
    (Push.on_section (ho.map φ) false V)
    (fun H _ => coarse_flags B hδ (by rw [Push.links]; exact hh))
  simpa only [mul_one,norm_one,one_pow,Complex.ofReal_re] using! j

end ChargeLimit.Force
