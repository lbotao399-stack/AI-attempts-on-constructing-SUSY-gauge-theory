import SparseMagnetic
import SpinMove
import MoveGap

/-! Rephase a Wilson frame by unit-modulus scalars. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def rephase (W : WilsonFrame I) (s : Axis → ℂ) (hu : ∀ i, star (s i) * s i = 1) :
    WilsonFrame I where
  T i := s i • W.T i
  gamma := W.gamma
  chir := W.chir
  shiftU i := by
    constructor
    · rw [star_smul,Matrix.mul_smul,Matrix.smul_mul,(W.shiftU i).1,smul_smul,
        mul_comm (s i),hu,one_smul]
    · rw [star_smul,Matrix.mul_smul,Matrix.smul_mul,(W.shiftU i).2,smul_smul,hu,one_smul]
  gammaSA := W.gammaSA
  gammaSq := W.gammaSq
  cliff := W.cliff
  spins i j := by
    change W.gamma i * (s j • W.T j) = (s j • W.T j) * W.gamma i
    rw [Matrix.mul_smul,Matrix.smul_mul,(W.spins i j).eq]
  chirSA := W.chirSA
  chirSq := W.chirSq
  graded := W.graded
  signs i := by
    change W.chir * (s i • W.T i) = (s i • W.T i) * W.chir
    rw [Matrix.mul_smul,Matrix.smul_mul,(W.signs i).eq]

theorem local_unit (a b c d : ℕ) (i : Axis) :
    star (spinPhases a b c d i) * spinPhases a b c d i = 1 := by
  have p : phaseQ * star phaseQ = 1 := by rw [mul_comm,phase_unit]
  have z : (starRingEnd ℂ) phaseQ * phaseQ = 1 := phase_unit
  have r : phaseQ * (starRingEnd ℂ) phaseQ = 1 := p
  fin_cases i <;> simp [spinPhases,star_pow,← mul_pow,z,r]

theorem matching_rephase {N : Side} (m : Matching) (hn : N.val = 20)
    (u : LineSite N → ℂ) (s : ScalarTest (oriented N m 0) u)
    (a b c d : ℕ) :
    ∃ y, ScalarTest (rephase (oriented N m 0) (spinPhases a b c d) (local_unit a b c d)) y := by
  obtain ⟨C,hc,comm,hop⟩ := oriented_move m 0 hn a b c d
  refine ⟨_,move_scalar_test _ _ u s C hc ?_ comm.symm.eq⟩
  intro i
  change _ = (spinPhases a b c d i • (oriented N m 0).T i) * C
  rw [Matrix.smul_mul,hop]

#print axioms local_unit
#print axioms matching_rephase
end Actual1655.EvenFlux
