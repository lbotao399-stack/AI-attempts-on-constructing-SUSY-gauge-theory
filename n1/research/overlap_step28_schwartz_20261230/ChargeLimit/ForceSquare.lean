import ChargeLimit.ForceOrbit
import ChargeLimit.ForceSix

/-! Incidence is pointwise and precedes any integration. For an active
square the trace varies by one single-parameter turn or is constant. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

def loop (p : Face N) (U : GaugeField (N*2)) :=
  plaquette U p.1 p.2.1 p.2.2

lemma still (h : ¬visits p e) (r : Bool) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    loop p (Equation.turn r e a t U) = loop p U := by
  unfold visits at h
  push Not at h
  simp only [loop,plaquette,Equation.untouched h.1,Equation.untouched h.2.1,
    Equation.untouched h.2.2.1,Equation.untouched h.2.2.2]

theorem moving (h : p ∈ incident e) (r : Bool) (a : Fin 3) (U : GaugeField (N*2)) :
    Orbit a (fun t => loop p (Equation.turn r e a t U)) := by
  obtain ⟨x,i,j⟩ := p
  obtain ⟨(h : i < j),k⟩ := hit_iff.mp h
  have u (y z : Paper.Lattice (N*2)) : (y,i) ≠ (z,j) :=
    fun q => h.ne (congrArg Prod.snd q)
  have v (y z : Paper.Lattice (N*2)) : (y,j) ≠ (z,i) := (u z y).symm
  have w (i j : Fin 4) : (x+unitStep i,j) ≠ (x,j) :=
    fun q => jump x i (congrArg Prod.fst q)
  rcases k with k|k|k|k <;> subst e <;> simp only [loop,plaquette]
  · simp only [Equation.untouched (v _ _),Equation.untouched (w j i)]
    exact ((Orbit.turn U _ r a).mul_right _).mul_right _
  · simp only [Equation.untouched (u _ _),Equation.untouched (w i j).symm]
    exact ((Orbit.turn U _ r a).mul_left _).mul_right _
  · simp only [Equation.untouched (u _ _),Equation.untouched (w i j)]
    exact ((Orbit.turn U _ r a).mul_right _).reverse.mul_left _
  simp only [Equation.untouched (v _ _),Equation.untouched (w j i).symm]
  exact ((Orbit.turn U _ r a).mul_left _).reverse.mul_left _

end ChargeLimit.Force
