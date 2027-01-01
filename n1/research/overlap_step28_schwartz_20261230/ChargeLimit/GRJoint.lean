import ChargeLimit.GRObservable
import ChargeLimit.GRRegular

/-! The two sectors on one real transverse pair in exactly the same Wilson units, including the explicit holonomy subtraction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
open scoped ComplexConjugate
open Screening (mesh tone rootOf phaseOf)
open Infrared (z)
variable {a b : Fin 4} {w : Space}
open Screening (Sites part shape)
variable {x : Lattice N} {s : Bool}

def joint (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  (waves N i j (mesh N * m) - uniform N i (mesh N * m) - Screening.vacuum (opposite N) i j) /
    Screening.wilsonCost N

theorem joint_eq (N : ℕ+) (i j : Fin 4) (hm : m ≠ 0) :
    joint N i j m = MeshLimit.coupled m (opposite N) i j := by
  rw [joint,← response_eq N i j hm,MeshLimit.coupled,MeshLimit.gauge,
    Screening.screening,sub_div,neg_div,sub_eq_add_neg]

theorem joint_limit (e : i ≠ j) (hm : 0 < m) :
    Tendsto (fun N : ℕ+ => joint N i j m - (-3 / Real.pi^2) * Real.log N.val) atTop
      (𝓝 (MeshLimit.constant i j m + FiniteScreen.finitePart i j)) := by
  simp_rw [joint_eq _ _ _ hm.ne']
  exact MeshLimit.coupled_limit e hm FiniteScreen.nat_top opposite

end ChargeLimit.VectorLoop.RealWave
