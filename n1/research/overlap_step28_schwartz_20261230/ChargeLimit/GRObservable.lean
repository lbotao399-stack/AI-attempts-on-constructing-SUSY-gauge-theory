import ChargeLimit.GRSymmetry
import ChargeLimit.GMCoupled

/-! A single transverse sine-cosine pair minus the constant-link response, all on real SU(2) backgrounds. -/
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

def waves (N : ℕ+) (i j : Fin 4) (h : ℝ) :=
  Screening.quad (energy (Screening.cosSite (opposite N) j) i h) +
  Screening.quad (energy (Screening.sinSite (opposite N) j) i h)

def uniform (N : ℕ+) (i : Fin 4) (h : ℝ) :=
  Screening.quad (energy (1 : Sites N) i h)

lemma zero_cost (N : ℕ+) (i : Fin 4) (h : ℝ) :
    Screening.quad (energy (0 : Sites N) i h) = 0 := by
  have he : energy (0 : Sites N) i h = fun _ => energy (0 : Sites N) i h 0 := by
    funext x
    simp only [energy,Q,G,R,W,corners,link,angle,Pi.zero_apply,zero_mul]
  rw [he,Screening.quad]
  simp

lemma waves_eq (N : ℕ+) (i j : Fin 4) (h : ℝ) :
    waves N i j h = pair N i j h 1 := by
  simp only [pair,first,shape,waves,Bool.false_eq_true,if_false,if_true]

lemma uniform_eq (N : ℕ+) (i j : Fin 4) (h : ℝ) :
    uniform N i h = pair N i j h 0 := by
  have hc : site N j 0 false = 1 := by funext x; simp [site,part,signal_at]
  have hs : site N j 0 true = 0 := by funext x; simp [site,part,signal_at]
  rw [pair,hc,hs,zero_cost,add_zero,uniform]

theorem response_eq (N : ℕ+) (i j : Fin 4) (hm : m ≠ 0) :
    MeshLimit.response N i j m =
      waves N i j (mesh N * m) - uniform N i (mesh N * m) := by
  have hh := mul_ne_zero (Screening.mesh_pos N).ne' hm
  simp only [MeshLimit.response,MeshLimit.traceAt,waves_eq,uniform_eq N i j,
    pair_eq N i j hh,mixed_neg N i j hh]
  ring

end ChargeLimit.VectorLoop.RealWave
