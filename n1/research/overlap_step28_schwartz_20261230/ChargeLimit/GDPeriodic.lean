import ChargeLimit.GLPrice
import ChargeLimit.APTransfer
import ChargeLimit.IRAdmissible

/-! Integer Fourier momenta with periodic boundary conditions, including zero and all wraparounds in either direction. -/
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

def corner : Space := WithLp.toLp 2 fun _ => (1/2:ℝ)

def momentum (q : Lattice N) := mesh N • (Annulus.index q - corner)

def translate (N : ℕ+) (j : Fin 4) (d : ℤ) :=
  Equiv.addRight (d • unitStep j : Lattice N)

def wave (N : ℕ+) (j : Fin 4) (d : ℤ) := ((d:ℝ)*mesh N) • axis j

lemma component (q : Lattice N) (i : Fin 4) :
    momentum q i = mesh N * label (q i) := by
  change mesh N * ((label (q i) : ℝ) + 1/2 - 1/2) = _
  rw [add_sub_cancel_right]

lemma wrap (q : Lattice N) (j : Fin 4) (d : ℤ) :
    z 1 (momentum (translate N j d q)) = z 1 (momentum q + wave N j d) := by
  funext a
  let b := if a = j then d else 0
  let c := label (translate N j d q a) - label (q a) - b
  have hc : (c : ZMod N.val) = 0 := by
    by_cases e : a = j <;>
      simp [c,Propagator.label_mod,translate,unitStep,b,e,zsmul_eq_mul]
  have hv : momentum (translate N j d q) a = (momentum q + wave N j d) a + mesh N * (c:ℝ) := by
    rw [component,PiLp.add_apply,component,wave,PiLp.smul_apply,smul_eq_mul,Infrared.axis_apply]
    simp only [c,Int.cast_sub,b]
    split <;> push_cast <;> ring
  simp only [z,one_smul]
  change Screening.phaseOf (momentum (translate N j d q) a) = _
  rw [hv,Screening.phase_add,Screening.integer _ _ hc,mul_one]
  rfl

end ChargeLimit.VectorLoop.FiniteDet
