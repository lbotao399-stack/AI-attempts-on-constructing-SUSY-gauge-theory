import ChargeLimit.Periodic.Split

/-! Keep both routed momentum shifts in the linear response to each real profile. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

def backwardFace (h : ℝ) :=
  move (wilson (charge p.c) p.i) momentum (translate p.N p.j 1).symm h (-p.freq)
def forwardFace (h : ℝ) :=
  move (wilson (charge p.c) p.i) momentum (translate p.N p.j 1) h p.freq

lemma slope (h : ℝ) : deriv p.W 0 =
    (RealWave.direction p.s).1 • p.backwardFace h +
    (RealWave.direction p.s).2 • p.forwardFace h := by
  have hs := (RealWave.wilson_s p.N p.c p.i p.j 1).matrix.differentiableAt (by norm_num)
  have he := FiniteDet.faces_ok p.N p.c p.i p.j 1 h
  exact splitting hs he.first he.second _

end Probe

end ChargeLimit.VectorLoop.WindowBound
