import ChargeLimit.GXProject
import ChargeLimit.GXKernel

/-! The local link exponential and the polarized four-link Wilson Hessian supply every required Fourier entry. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Screening (mesh mesh_pos)
open Propagator (label)
variable {N : ℕ+} {q : Lattice N} {d : ℤ}
variable {p k' : Lattice N} {x y : ℂ}
variable {f : ℂ → ℂ → ℂ}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {P : Jet I J} {c : Root}

def wilsonPiece (c : Root) (i : Fin 4) : Piece Pol Pol := wilsonEntry c i 1

def gradPiece (c : Root) (i : Fin 4) : Piece Pol Sc :=
  fun _ u _ a _ => neighbor (charge c) i 1 u a

lemma samples_wilson (c : Root) (i : Fin 4) (h : ℝ) :
    Sampled (wilsonPiece c i) (wilson (charge c) i) h := by
  refine ⟨wilson_local c i,wilson_turn c i,?_,?_,?_⟩
  · intro u w a b
    simpa only [Complex.ofReal_one,one_pow,one_mul] using! (wilson_entries c i 1 h u w a b).1
  · intro v u w a b he
    rw [wilsonPiece,wilson_row c i u w a b he]
    simpa only [Complex.ofReal_one,one_mul] using! (wilson_entries c i 1 h u w a b).2.1.deriv
  intro u w a b
  exact (wilson_entries c i 1 h u w a b).2.2.deriv

lemma neighbor_local (l : ℝ) (i : Fin 4) (u : Space) (a : Fin 4) :
    Local (neighbor l i 1 u a) := by
  refine ⟨fun y => (neighbor_diff ..).differentiableAt,?_,?_⟩
  · rw [show neighbor l i 1 u a 0 = fun y => neighbor l i 1 u a y 0 from by
      funext y; simp [neighbor]]
    exact (neighbor_diff ..).differentiableAt
  unfold pos
  simp_rw [fun y => (neighbor_diff l i 1 u a y).deriv]
  fun_prop

lemma samples_grad (c : Root) (i : Fin 4) (h : ℝ) :
    Sampled (gradPiece c i) (grad (charge c) i) h := by
  refine ⟨fun _ _ _ _ _ => neighbor_local ..,?_,?_,?_,?_⟩
  · intro v u w a b x y
    simp only [gradPiece,neighbor,add_comm]
  · intro u w a b
    simpa only [Complex.ofReal_one,one_mul] using! (gradient_entries c i 1 h u w a).1
  · intro v u w a b _
    exact (gradient_entries c i 1 h u w a).2.1.deriv
  intro u w a b
  simpa only [Complex.ofReal_one,one_mul] using! (gradient_entries c i 1 h u w a).2.2

end ChargeLimit.VectorLoop.FiniteDet
