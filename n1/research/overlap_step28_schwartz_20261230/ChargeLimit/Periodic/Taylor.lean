import ChargeLimit.Periodic.Energy

/-! Uniform real remainder for the two unsubtracted log determinants with the exact quadratic coefficient. -/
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

def taylorCap (m : ℝ) := 6 * rootCap m

lemma taylorCap_pos (m : ℝ) : 0 < taylorCap m := by
  have := unitPrice_pos m
  unfold taylorCap rootCap
  positivity

lemma fourth_energy (N : ℕ+) (i j : Fin 4) (hm : 0 < m) (s : Bool) :
    Fourth (RealWave.energy (Secant.shape N j s) i (mesh N*m)) (disk N m/2)
      (Fintype.card Root * (rootCap m * N.val^8)) :=
  Fourth.total (fourth_entry N i j hm s)

theorem taylor (i j : Fin 4) (hm : 0 < m) (ht : |t| < disk N m / 2) :
    |Secant.sum N i j (mesh N*m) t - t^2 * RealWave.waves N i j (mesh N*m)| ≤
      taylorCap m * N.val^8 * t^4 := by
  have hh := ((fourth_energy N i j hm false).plus (fourth_energy N i j hm true))
  have he : ∀ t, Secant.sum N i j (mesh N*m) (-t) = Secant.sum N i j (mesh N*m) t :=
    fun t => by simp only [Secant.sum,Secant.even]
  have hp := hh.recover (half_pos (disk_pos N m)) he
    (Secant.variation N i j (physical_pos N hm).ne') t ht
  refine hp.trans_eq ?_
  rw [show Fintype.card Root = 3 by simp [Root],Nat.cast_ofNat,taylorCap]
  ring

end ChargeLimit.VectorLoop.WindowBound
