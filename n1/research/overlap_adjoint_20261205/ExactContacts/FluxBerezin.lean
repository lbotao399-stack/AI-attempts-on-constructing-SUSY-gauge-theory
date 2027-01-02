import ExactContacts.FluxOperator
import ExactContacts.Read

/-! # Every word with the original magnetic Berezin orientation -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

theorem oriented (e : Even n) (d : Fin 4 → ℤ) :
    jac ((LatticeMove.translate (n:=n) d).slot) (fun _ => 1) = 1 := by
  have h := unit_mass_vacuum e (1 : Config n)
  rw [Move.vacuum_eq,berezin_eq,unit_mass_matrix] at h
  have r := berezinOf_subst (LatticeMove.translate d).slot (fun _ => 1)
    (M:=charge (n:=n)) (M':=charge) (fun i j => by
      rw [one_mul,one_mul,←permute_entry d (charge (n:=n)) i j,charge,permute_spin]) 1
  rw [map_one,h,mul_one] at r
  exact r.symm

def moveWord (d : Fin 4 → ℤ) : Obs n →ₐ[ℂ] Obs n :=
  subst (LatticeMove.translate d).slot (fun _ => 1)

theorem move_berezin (e : Even n) (d : Fin 4 → ℤ) (A : Config n) (m : ℝ) (w : Obs n) :
    Magnetic.berezin (move d A) m w = Magnetic.berezin A m (moveWord d w) := by
  have h := berezinOf_subst (LatticeMove.translate d).slot (fun _ => 1)
    (M:=Magnetic.majorana A m) (M':=Magnetic.majorana (move d A) m)
    (fun i j => by rw [one_mul,one_mul,←permute_entry d (Magnetic.majorana A m) i j,permute_majorana]) w
  rw [oriented e,one_mul] at h
  exact h.symm

theorem move_full (e : Even n) (d : Fin 4 → ℤ) (β m : ℝ) (O : Config n → Obs n) :
    Magnetic.integral β m (fun A => moveWord d (O (move d A))) =
      Magnetic.integral β m O := by
  conv_rhs =>
    unfold Magnetic.integral
    rw [← integral_move d]
  unfold Magnetic.integral
  simp only [move_density,move_berezin e]

theorem move_gaussian (e : Even n) (d : Fin 4 → ℤ) (A : Config n) (w : Obs n) :
    gaussian (charge * Magnetic.overlap (move d A)) (ExactContacts.Marked.letters w) =
      gaussian (charge * Magnetic.overlap A) (ExactContacts.Marked.letters (moveWord d w)) := by
  rw [←read_all,←read_all,←majorana_zero,←majorana_zero]
  exact move_berezin e d A 0 w

end ExactContacts.FluxShift
