import ChargeLimit.Plaquettes.EndPoint

/-! Reflect the first lattice coordinate. A reflected edge reverses orientation only on that axis. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}

def reflect (x : Paper.Lattice N) : Paper.Lattice N :=
  fun i => if i = 0 then -x i else x i

lemma twice (x : Paper.Lattice N) : reflect (reflect x) = x := by
  funext i
  by_cases h : i = 0 <;> simp [reflect,h]

lemma forward (x : Paper.Lattice N) :
    reflect (x + unitStep 0) = reflect x - unitStep 0 := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [reflect,unitStep]
    abel
  simp [reflect,h,unitStep]

lemma backward (x : Paper.Lattice N) :
    reflect (x - unitStep 0) = reflect x + unitStep 0 := by
  apply eq_add_of_sub_eq
  rw [← forward,sub_add_cancel]

lemma transverse (x : Paper.Lattice N) (hi : i ≠ 0) :
    reflect (x + unitStep i) = reflect x + unitStep i := by
  funext j
  by_cases h : j = 0
  · subst j
    simp [reflect,unitStep,hi.symm]
  simp [reflect,h]

def edge (e : Edge N) : Edge N :=
  (if e.2 = 0 then reflect e.1 - unitStep 0 else reflect e.1,e.2)

lemma involutive (N : ℕ+) : Function.Involutive (edge (N:=N)) := by
  rintro ⟨x,i⟩
  by_cases h : i = 0 <;> simp [edge,h,backward,twice]

def invert (i : Fin 4) (g : SU2) : SU2 := if i = 0 then g⁻¹ else g

def mirror (V : GaugeField N) : GaugeField N := fun e => invert e.2 (V (edge e))

lemma mirror_invol (V : GaugeField N) : mirror (mirror V) = V := by
  funext e
  simp only [mirror,involutive N e]
  by_cases h : e.2 = 0 <;> simp [invert,h,edge]

end ChargeLimit.JointLaw
