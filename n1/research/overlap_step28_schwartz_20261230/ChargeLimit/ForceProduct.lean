import ChargeLimit.ForceSquare
import ChargeLimit.ForceBound
import ChargeLimit.EquationDensity

/-! The unshifted, entire-in-coupling fine Wilson product. Define the
replacement on each physical plaquette before the Haar integral. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

def faces (N : ℕ+) : Finset (Face N) := Finset.univ.filter fun p => p.2.1 < p.2.2

def density (z : ℂ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :=
  ∏ p ∈ faces N, atom z c (loop p U)

def path (r : Bool) (e : Edge (N*2)) (a : Fin 3) (U : GaugeField (N*2)) (p : Face N)
    (t : ℝ) := loop p (Equation.turn r e a t U)

def replacement (r : Bool) (e : Edge (N*2)) (a : Fin 3) (z : ℂ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) (p : Face N) :=
  (∏ q ∈ (faces N).erase p, atom z c (loop q U)) * strike z c (path r e a U p)

def force (r : Bool) (e : Edge (N*2)) (a : Fin 3) (z : ℂ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) := ∑ p ∈ incident e, replacement r e a z c U p

lemma physical (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    density β c U = (wilsonWeight β c U : ℂ) := by
  simp only [density,faces,Finset.prod_filter,atom_real,loop,tr,wilsonWeight,
    Complex.ofReal_prod,apply_ite,Complex.ofReal_one]

lemma on_face (h : p ∈ incident e) : p ∈ faces N :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hit_iff.mp h).1⟩

@[simp] lemma path_zero (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (U : GaugeField (N*2)) (p : Face N) : path r e a U p 0 = loop p U := by
  rw [path,Equation.turn_zero]

lemma moves (h : p ∈ incident e) (r : Bool) (a : Fin 3) (U : GaugeField (N*2)) :
    Orbit a (path r e a U p) := moving h r a U

lemma local_deriv (hc : IsCutoff c) (hp : p ∈ faces N) (r : Bool) (e : Edge (N*2))
    (a : Fin 3) (z : ℂ) (U : GaugeField (N*2)) :
    HasDerivAt (fun t => atom z c (path r e a U p t))
      (if p ∈ incident e then strike z c (path r e a U p) else 0) 0 := by
  split
  · next h => exact atom_deriv hc (moves h r a U) z
  next h =>
    have k : ¬visits p e := fun q => h (hit_iff.mpr ⟨(Finset.mem_filter.mp hp).2,q⟩)
    simp only [path,still k]
    exact hasDerivAt_const _ _

end ChargeLimit.Force
