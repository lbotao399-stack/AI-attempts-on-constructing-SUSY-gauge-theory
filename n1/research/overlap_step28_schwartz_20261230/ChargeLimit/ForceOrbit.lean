import ChargeLimit.ForceTrace

/-! A single fine turn enters a Wilson loop as one oriented exponential
between fixed multipliers. This class is closed under reversal. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

def spin (r : Bool) (a : Fin 3) (t : ℝ) := if r then (arc a t)⁻¹ else arc a t

def Orbit (a : Fin 3) (f : ℝ → SU2) :=
  ∃ (L R : SU2) (b : Bool), ∀ t, f t = L * spin b a t * R

variable {f : ℝ → SU2}

lemma Orbit.mul_right (h : Orbit a f) (g : SU2) : Orbit a (fun t => f t * g) := by
  obtain ⟨L,R,b,h⟩ := h
  exact ⟨L,R*g,b,fun t => by simp only [h,mul_assoc]⟩

lemma Orbit.mul_left (h : Orbit a f) (g : SU2) : Orbit a (fun t => g * f t) := by
  obtain ⟨L,R,b,h⟩ := h
  exact ⟨g*L,R,b,fun t => by simp only [h,mul_assoc]⟩

lemma Orbit.reverse (h : Orbit a f) : Orbit a (fun t => (f t)⁻¹) := by
  obtain ⟨L,R,b,h⟩ := h
  refine ⟨R⁻¹,L⁻¹,!b,fun t => ?_⟩
  cases b <;> simp [h,spin,_root_.mul_inv_rev,mul_assoc]

lemma Orbit.turn (U : GaugeField N) (e : Edge N) (r : Bool) (a : Fin 3) :
    Orbit a (fun t => Equation.turn r e a t U e) := by
  cases r
  · exact ⟨1,U e,false,fun t => by simp [Equation.turn,Equation.mirror,turnLink,spin]⟩
  exact ⟨U e,1,true,fun t => by simp [Equation.right,spin]⟩

lemma displacement (b : Bool) (a : Fin 3) (t : ℝ) :
    spin b a t = arc a (if b then -t else t) := by
  cases b <;> simp [spin,Equation.arc_neg]

lemma initial (b : Bool) (a : Fin 3) : spin b a 0 = 1 := by simp [spin,arc_zero]

end ChargeLimit.Force
