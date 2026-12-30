import TwoPlanes
import FormCorrection
import PlaneTransfer

/-! The three disjoint pairings of the physical directions. Relabel
the gammas AND shifts to use the two positively oriented Weyl pairs. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

inductive Matching
  | direct | crossing | outside

def pairedLabel : Matching → Label
  | .direct => (true,false,false,false,false,true)
  | .crossing => (false,true,false,false,true,false)
  | .outside => (false,false,true,true,false,false)

def matchingAxis : Matching → Axis → Axis
  | .direct => id
  | .crossing => ![2,0,1,3]
  | .outside => ![0,3,1,2]

theorem axes_perm (m : Matching) : Function.Bijective (matchingAxis m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  cases m <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

def axesOrder (m : Matching) := Equiv.ofBijective _ (axes_perm m)

theorem paired_table (m : Matching) :
    let f := fun i j => fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j)
    fluxParity (pairedLabel m) = true ∧ f 0 1 = 1 ∧ f 2 3 = 1 ∧
      f 0 2 = 0 ∧ f 0 3 = 0 ∧ f 1 2 = 0 ∧ f 1 3 = 0 := by
  cases m <;> decide

variable {I : Type} [Fintype I] [DecidableEq I]

def permFrame (W : WilsonFrame I) (p : Equiv.Perm Axis) : WilsonFrame I where
  T i := W.T (p i)
  gamma i := W.gamma (p i)
  chir := W.chir
  shiftU i := W.shiftU (p i)
  gammaSA i := W.gammaSA (p i)
  gammaSq i := W.gammaSq (p i)
  cliff i j ne := W.cliff (p i) (p j) (p.injective.ne ne)
  spins i j := W.spins (p i) (p j)
  chirSA := W.chirSA
  chirSq := W.chirSq
  graded i := W.graded (p i)
  signs i := W.signs (p i)

theorem perm_wilson (W : WilsonFrame I) (p : Equiv.Perm Axis) :
    (permFrame W p).H0 = W.H0 := by
  unfold WilsonFrame.H0
  exact congrArg (fun x : Op I => -1 + x) (Equiv.sum_comp p W.inc)

theorem perm_hermitian (W : WilsonFrame I) (p : Equiv.Perm Axis) :
    (permFrame W p).H = W.H := by rw [WilsonFrame.H,perm_wilson]; rfl

theorem perm_overlap (W : WilsonFrame I) (p : Equiv.Perm Axis) :
    (permFrame W p).overlap = W.overlap := by
  rw [WilsonFrame.overlap,perm_hermitian]; rfl

def oriented (N : Side) (m : Matching) (α : Axis → ℝ) :=
  permFrame (firstLine N (pairedLabel m) α) (axesOrder m)

variable {N : Side} (m : Matching) (α : Axis → ℝ)

theorem oriented_safe (hn : N.val = 20) : Safe (oriented N m α).H := by
  rw [oriented,perm_hermitian]
  exact (magnetic_safe N (pairedLabel m) α hn.ge).2.2 (0,0)

theorem oriented_pair (hn : N.val = 20) (i j : Axis)
    (h : fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j) = 1) :
    let T := (oriented N m α).T
    T i * T j = phaseQ • (T j * T i) := by
  have q := magnetic_shift N (pairedLabel m) α (0,0) (axesOrder m i) (axesOrder m j)
  dsimp only at q
  have p : cartanPhase (strength N * (1:ℤ)) (0,0) = phaseQ := by
    simp [cartanPhase,strength,hn,formTheta,phaseQ]
    congr 1
    ring
  rw [h,p] at q
  exact q

theorem oriented_cross (N : Side) (i j : Axis)
    (h : fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j) = 0) :
    let T := (oriented N m α).T
    T i * T j = T j * T i := by
  have q := magnetic_shift N (pairedLabel m) α (0,0) (axesOrder m i) (axesOrder m j)
  dsimp only at q
  have r : cartanPhase (strength N * (0:ℤ)) (0,0) = 1 := by simp [cartanPhase]
  rw [h,r,one_smul] at q
  exact q

theorem oriented_charge (N : Side) :
    Module.finrank ℂ (oriented N m α).overlap.mulVecLin.ker =
      chargedCount N (pairedLabel m) α := by
  rw [oriented,perm_overlap]; rfl

#print axioms axes_perm
#print axioms paired_table
#print axioms perm_wilson
#print axioms perm_hermitian
#print axioms perm_overlap
#print axioms oriented_safe
#print axioms oriented_pair
#print axioms oriented_cross
#print axioms oriented_charge
end Actual1655.EvenFlux
