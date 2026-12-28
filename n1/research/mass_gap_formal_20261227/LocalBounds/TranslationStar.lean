import LocalBounds.Gelfand
import LocalBounds.StarSlope
import LocalBounds.CanonicalTranslation
import LocalBounds.Axial

/-!
# The commutative algebra of translations and a countable energy exhaustion

Only positive integer windows are used. The given norm derivatives of
the extended low-energy translations put all compressed momentum
operators in the same norm-closed algebra.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

theorem Compose.cut_star (s : Sector D) {b : ℝ} (hb : 0 ≤ b) :
    star (s.P b) = s.P b := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,s.cut.hermitian b hb]

theorem Compose.cut_mul (s : Sector D) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    s.P a * s.P b = s.P a ∧ s.P b * s.P a = s.P a := by
  have h : s.P b * s.P a = s.P a := ContinuousLinearMap.ext (s.nest ha hab)
  refine ⟨?_,h⟩
  simpa only [star_mul,cut_star s ha,cut_star s (ha.trans hab)] using congrArg star h

def Compose.motionAtoms (m : Motion s) : Set (Op H) :=
  Set.range m.U ∪ Set.range (fun n => s.P (level n))

theorem Compose.motion_atoms_star (m : Motion s) :
    ∀ a ∈ motionAtoms m, star a ∈ motionAtoms m := by
  rintro _ (⟨x,rfl⟩ | ⟨n,rfl⟩)
  · exact Or.inl ⟨-x,(m.unitary x).symm⟩
  · exact Or.inr ⟨n,(cut_star s (level_pos n).le).symm⟩

theorem Compose.motion_atoms_comm (m : Motion s) :
    ∀ a ∈ motionAtoms m, ∀ b ∈ motionAtoms m, a*b = b*a := by
  rintro _ (⟨x,rfl⟩ | ⟨n,rfl⟩) _ (⟨y,rfl⟩ | ⟨k,rfl⟩)
  · rw [← m.add,← m.add,add_comm x y]
  · exact (ambient_reduce m (level_pos k).le x).symm.eq
  · exact (ambient_reduce m (level_pos n).le y).eq
  · rcases le_total (level n) (level k) with h|h
    · exact (cut_mul s (level_pos n).le h).1.trans (cut_mul s (level_pos n).le h).2.symm
    · exact (cut_mul s (level_pos k).le h).2.trans (cut_mul s (level_pos k).le h).1.symm

abbrev Compose.motionAlgebra (m : Motion s) := closedStar (motionAtoms m)

theorem Compose.motion_comm (m : Motion s) : ∀ a b : motionAlgebra m, a*b = b*a :=
  closed_star_comm _ (motion_atoms_comm m) (motion_atoms_star m)

def Compose.moveOp (m : Motion s) (x : Spacetime) : motionAlgebra m :=
  ⟨m.U x,closed_star_contains (motionAtoms m) (Or.inl ⟨x,rfl⟩)⟩

def Compose.windowOp (m : Motion s) (n : ℕ) : motionAlgebra m :=
  ⟨s.P (level n),closed_star_contains (motionAtoms m) (Or.inr ⟨n,rfl⟩)⟩

def Compose.cutMove (m : Motion s) (n : ℕ) (x : Spacetime) : motionAlgebra m :=
  moveOp m x * windowOp m n - windowOp m n + 1

theorem Compose.cut_move_val (g : Generators m) (n : ℕ) (x : Spacetime) :
    (cutMove m n x).val = (m.tr (level n)).R x := by
  exact ContinuousLinearMap.ext fun v => (cut_extensions g (level_pos n) x v).2.symm

theorem Compose.cut_move_derivative (g : Generators m) (n : ℕ) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => (cutMove m n (t • Hook.e i)).val)
      (-Complex.I • s.right (level_pos n).le (g.π i)) 0 := by
  have e := g.right _ (level_pos n) i
  unfold HasLineDerivAt at e
  simp only [zero_add] at e
  simp only [cut_move_val g]
  exact e

theorem Compose.momentum_member (g : Generators m) (n : ℕ) (i : Fin 4) :
    s.right (level_pos n).le (g.π i) ∈ motionAlgebra m := by
  have h := closed_star_derivative (A := motionAlgebra m) (closed_star_closed _)
    (fun t => (cutMove m n (t • Hook.e i)).property) (cut_move_derivative g n i)
  have h' := (motionAlgebra m).smul_mem h Complex.I
  rwa [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at h'

def Compose.momentumOp (g : Generators m) (n : ℕ) (i : Fin 4) : motionAlgebra m :=
  ⟨s.right (level_pos n).le (g.π i),momentum_member g n i⟩

theorem Compose.momentum_star (g : Generators m) (n : ℕ) (i : Fin 4) :
    star (momentumOp g n i) = momentumOp g n i := by
  let d := level n
  have hd := (level_pos n).le
  let A := s.right hd (g.π i)
  have low (x : H) : s.P d (A x) = A x :=
    (generator_band g hd i (s.cut.core hd x) (s.cut.core_fixed hd x)).1
  apply Subtype.ext
  change ContinuousLinearMap.adjoint A = A
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    _ = ⟪A x,s.P d y⟫_ℂ := by rw [← s.cut.hermitian d hd,low]
    _ = ⟪s.P d x,A y⟫_ℂ := by
      have h := (g.π i).pair (s.cut.core hd x) (s.cut.core hd y)
      rw [g.hermitian] at h
      exact h
    _ = _ := by rw [s.cut.hermitian d hd,low]

theorem Compose.momentum_window (g : Generators m) {n k : ℕ} (hn : n ≤ k) (i : Fin 4) :
    momentumOp g k i * windowOp m n = momentumOp g n i := by
  have le : level n ≤ level k := by unfold level; exact add_le_add (Nat.cast_le.mpr hn) le_rfl
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  have h : s.cut.core (level_pos k).le (s.P (level n) v) = s.cut.core (level_pos n).le v :=
    Subtype.ext (s.nest (level_pos n).le le v)
  exact congrArg (fun x : D => ((g.π i).act x : H)) h

theorem Compose.window_idem (m : Motion s) (n : ℕ) :
    windowOp m n * windowOp m n = windowOp m n :=
  Subtype.ext (cut_mul s (level_pos n).le le_rfl).1

#print axioms XuGap.Compose.cut_star
#print axioms XuGap.Compose.cut_mul
#print axioms XuGap.Compose.motion_atoms_star
#print axioms XuGap.Compose.motion_atoms_comm
#print axioms XuGap.Compose.motion_comm
#print axioms XuGap.Compose.cut_move_val
#print axioms XuGap.Compose.cut_move_derivative
#print axioms XuGap.Compose.momentum_member
#print axioms XuGap.Compose.momentum_star
#print axioms XuGap.Compose.momentum_window
#print axioms XuGap.Compose.window_idem
end XuGap
