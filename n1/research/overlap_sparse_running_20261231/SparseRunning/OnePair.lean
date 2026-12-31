import SparseRunning.Native
import SparseRunning.LogLimit

/-! A substitution inside the original Theories quantifier. With a frame, the cap is automatic. The uncentered input uses z = 0. Any subtraction gives exactly the same inequalities. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SparseRunning

def window (T : Theory) := min (lengthBound T) 21

def NativePair (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∃ f g : Test, TimeOrdered ![f,g] ∧ ∃ h : ℝ, 0 < h ∧
      rawBlocks s 0 n.φ n.φb f g h (window (P.limit s).T) ∧
      rawHigh s 0 n.φ n.φb f g h

variable {P : Programme} {E : Euclid P} {n : Names}

theorem original_pair (names : Named P n) (run : RunningWitness P) : NativePair P n := by
  intro s e
  obtain ⟨f,g,o,h⟩ := (logLower_of_running run) s e
  obtain ⟨z,p,l⟩ := h n.φ n.φb (names s).φ (names s).φb
  refine ⟨f,g,o,1,one_pos,(raw_iff s _ _ _ f g _ o _).mpr (quadratic p ?_ _)⟩
  apply (l.comp (radius_zero one_pos)).congr'
  refine Eventually.of_forall fun m => ?_
  simp only [Function.comp_apply, observe, radius, Real.log_exp]
  push_cast
  ring

theorem from_native (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (frame : ShortDistanceFrame freeM P) (names : Named P n) (test : NativePair P n) :
    ProbeWitness P := by
  intro s e
  obtain ⟨F, _, _, _⟩ := frame s e (built l c chosen s).rotations
  obtain ⟨f,g,o,h,hp,x⟩ := test s e
  rw [window,min_eq_left (uniform F)] at x
  exact ⟨f,g,o,n.φ,n.φb,(names s).φ,(names s).φb,h,hp,(raw_iff _ _ _ _ _ _ _ o _).mp x⟩

theorem fixed_grid (s : Selection P.R) (z : Shift) {f g : Test} (o : TimeOrdered ![f,g])
    (h : ℝ) (x : rawBlocks s z n.φ n.φb f g h 21) (y : rawHigh s z n.φ n.φb f g h) :
    rawBlocks s 0 n.φ n.φb f g h (window (P.limit s).T) ∧ rawHigh s 0 n.φ n.φb f g h := by
  obtain ⟨a,b⟩ := (raw_iff _ _ _ _ _ _ _ o _).mp ⟨x,y⟩
  exact (raw_iff _ _ _ _ _ _ _ o _).mpr ⟨restrict_blocks a (min_le_right _ _),b⟩

end SparseRunning

#print axioms SparseRunning.original_pair
#print axioms SparseRunning.from_native
#print axioms SparseRunning.fixed_grid
