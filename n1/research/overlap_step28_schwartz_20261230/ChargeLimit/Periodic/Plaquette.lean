import ChargeLimit.Periodic.Taylor

/-! Exact Cartan angle of the four stored links of a Wilson plaquette with the normalized generator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq wilsonCost)
variable {p : Plaq N} {x : Lattice N}

lemma axis_plus (x y t : ℝ) :
    Tree.axis 2 (x+y) t = Tree.axis 2 x t * Tree.axis 2 y t := by
  unfold Tree.axis Adapter.old
  rw [add_mul,mul_add,arc_add]

lemma angle (x t : ℝ) : Force.energy (Tree.axis 2 x t) = 1 - Real.cos (x*t/2) := by
  simp [Force.energy,Force.tr,Tree.axis,Adapter.old,arc,trace_fin_two,pauli,-Complex.ofReal_cos,
    show -1/2 * (x*t) = -(x*t/2) by ring]

lemma path_face (i j : Fin 4) (s : Bool) (t : ℝ) (p : Plaq N) :
    Paper.plaquette (Secant.path N i j s t) p.1 p.2.1 p.2.2 =
      Tree.axis 2 (circulation (mode i j s N) p 2) t := by
  simp only [Secant.path,mode,Paper.plaquette,Screening.probe_eq,← axis_plus,
    ← Screening.axis_sub,circulation,Whitney.curl,Pi.sub_apply,Whitney.diff,probe,
    true_and]
  congr 1
  ring

lemma length_sq (i j : Fin 4) (s : Bool) (p : Plaq N) :
    Tree.lengthSq (circulation (mode i j s N) p) = (circulation (mode i j s N) p 2)^2 := by
  simp [Tree.lengthSq,Fin.sum_univ_three,circulation,mode,Whitney.curl,
    Screening.profile_diff]

end ChargeLimit.VectorLoop.WindowBound
