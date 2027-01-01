import ChargeLimit.ModeWard

/-! The measured tree derivative at the actual optimal lifts, including projection and sign. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

open Cube (proj proj_square proj_slide proj_even)
open Channel (Form gammaForm Covector)

open Tree (Links field factor symmetricForce)
variable {f : SU2 → ℝ} (K : Force.Collar f) {β : ℝ}

def projected (β : ℝ) (hf : IsCutoff f) (z : Phase) (c : Bool) (v w : ℂ)
    (x : Lattice N) (a : Fin 3) (V : GaugeField (N*2)) : Spin :=
  proj c * record z x a (fun s => Tree.response β hf v w x s V) * proj (!c)

variable {U : ℝ → GaugeField N} {A : Links N} {V : ℝ → GaugeField (N*2)}

theorem equations (k : Tree.Tangent U A) (hf : Tree.Feasible U V)
    (hb : β ≠ 0) (hz : 0 < factor K β)
    (hm : Tree.HasRate β f V (factor K β * (Tree.effective A / 4)))
    (l : Fin 4 → ℤ) (c : Bool) {t : ℂ} (ht : t ≠ 0) (v w : ℂ)
    (x : Lattice N) (a : Fin 3) (s b : Fin 4) :
    HasDerivAt (fun q => projected β K.valid (phase (angle N l)) c v w x a (V q) s b)
      (output K β (phase (angle N l)) c t v w A x a s b) 0 := by
  rw [← (antiperiodic N l).project K β c ht v w A x a]
  simp only [projected,Cube.proj,Matrix.mul_diagonal,Matrix.diagonal_mul,record,Matrix.of_apply]
  exact ((Tree.equations K k hf hb hz hm v w
    (probe (test (phase (angle N l)) x a b)) x s).const_mul _).mul_const _

end ChargeLimit.Dispersion
