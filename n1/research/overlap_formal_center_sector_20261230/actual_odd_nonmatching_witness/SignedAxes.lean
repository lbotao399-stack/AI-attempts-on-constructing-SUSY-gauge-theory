import SpinIso
import TwistTensor

/-! Negate the gamma whenever its unitary shift is reversed. This
keeps each Wilson increment, including its symmetric contribution. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def signedAxes (W : WilsonFrame I) (p : Equiv.Perm Axis) (s : Axis → Bool) :
    WilsonFrame I where
  T i := if s i then star (W.T (p i)) else W.T (p i)
  gamma i := if s i then -W.gamma (p i) else W.gamma (p i)
  chir := W.chir
  shiftU i := by split; exact Unitary.star_mem (W.shiftU _); exact W.shiftU _
  gammaSA i := by split; exact (W.gammaSA _).neg; exact W.gammaSA _
  gammaSq i := by split <;> simp [W.gammaSq]
  cliff i j ne := by
    have a := W.cliff (p i) (p j) (p.injective.ne ne)
    split_ifs <;> simp [a]
  spins i j := by
    split_ifs
    · exact (W.spin_star _ _).neg_left
    · exact (W.spins _ _).neg_left
    · exact W.spin_star _ _
    · exact W.spins _ _
  chirSA := W.chirSA
  chirSq := W.chirSq
  graded i := by split <;> simp [W.graded]
  signs i := by split; exact W.chir_star _; exact W.signs _

theorem signed_inc (W : WilsonFrame I) (p : Equiv.Perm Axis) (s : Axis → Bool) (i : Axis) :
    (signedAxes W p s).inc i = W.inc (p i) := by
  simp only [WilsonFrame.inc,WilsonFrame.diff,WilsonFrame.lap,signedAxes]
  split
  · rw [star_star,add_comm (star _),← neg_sub (W.T (p i)),smul_neg,neg_mul_neg]
  rfl

theorem signed_hermitian (W : WilsonFrame I) (p : Equiv.Perm Axis) (s : Axis → Bool) :
    (signedAxes W p s).H = W.H := by
  have x : (signedAxes W p s).H0 = W.H0 := by
    simp only [WilsonFrame.H0,signed_inc,Equiv.sum_comp p W.inc]
  rw [WilsonFrame.H,x]
  rfl

theorem signed_gamma (N : Side) (l : Label) (α : Axis → ℝ) (p : Equiv.Perm Axis)
    (s : Axis → Bool) (i : Axis) :
    (signedAxes (firstLine N l α) p s).gamma i = spin N (Fin 1) (signedGamma p s i) := by
  simp only [signedAxes,signedGamma]
  split
  · rw [spin_neg]
    rfl
  rfl

#print axioms signed_inc
#print axioms signed_hermitian
#print axioms signed_gamma
end Actual1655.EvenFlux
