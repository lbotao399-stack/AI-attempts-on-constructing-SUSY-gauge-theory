import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace ActualMeasuredForestU01432

open scoped Matrix BigOperators
open MeasureTheory Complex Matrix
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01

/-- The original i-Pauli basis matrices are actual SU(2) elements,
    giving rotations through pi about the chosen color axis. -/
theorem basis_unitary (i : Fin 3) :
    colorBasis i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  change star (colorBasis i) * colorBasis i = 1 ∧
    colorBasis i * star (colorBasis i) = 1
  constructor <;> ext a b <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [colorBasis, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.I_sq]

theorem basis_det (i : Fin 3) : (colorBasis i).det = 1 := by
  fin_cases i <;>
    norm_num [colorBasis, Matrix.det_fin_two, Complex.I_sq]

def axisTurn (i : Fin 3) : SU2 :=
  ⟨⟨colorBasis i, basis_unitary i⟩, basis_det i⟩

theorem axisFund (i : Fin 3) :
    fundamental (axisTurn i) = colorBasis i := rfl

theorem axisConj (i b : Fin 3) :
    colorBasis i * colorBasis b * star (colorBasis i) =
      if i = b then colorBasis b else -colorBasis b := by
  fin_cases i <;> fin_cases b <;> ext c d <;> fin_cases c <;> fin_cases d <;>
    norm_num [colorBasis, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two, Complex.I_sq] <;> ring

/-- Actual adjoint matrix in the original orthonormal i-Pauli coordinates. -/
theorem axisAdjoint (i a b : Fin 3) :
    adMatrix (axisTurn i) a b =
      if a = b then if i = b then 1 else -1 else 0 := by
  change (adjColor (axisTurn i) a b : ℂ) = _
  rw [adjColor_eq_colorCoeff, axisFund, axisConj]
  by_cases h : i = b
  · rw [if_pos h, colorCoeff_basis]
    by_cases hab : a = b <;> simp [hab,h]
  · rw [if_neg h]
    rw [show -colorBasis b = ((-1 : ℝ) : ℂ) • colorBasis b by simp]
    rw [colorCoeff_smul, colorCoeff_basis]
    by_cases hab : a = b <;> simp [hab,h]

theorem axisLeftNeg (i a b : Fin 3) (g : SU2) (h : i ≠ a) :
    adMatrix (axisTurn i * g) a b = -adMatrix g a b := by
  rw [adjoint_mul, Matrix.mul_apply]
  simp_rw [axisAdjoint]
  rw [Finset.sum_eq_single a]
  · simp [h]
  · intro j hj hjn
    simp [Ne.symm hjn]
  · simp

/-- Each oriented occurrence records the physical old edge and its
    transformed value. Fundamental and inverse traversals are fixed. -/
def oldProduct (p : List (SU2 × SU2)) : SU2 := (p.map Prod.fst).prod
def heldProduct (p : List (SU2 × SU2)) : SU2 := (p.map Prod.snd).prod

def terminal (g : SU2) (p : List (SU2 × SU2)) : SU2 :=
  (heldProduct p)⁻¹ * g * oldProduct p

theorem terminal_step (g : SU2) (p : List (SU2 × SU2)) (u v : SU2) :
    terminal g (p ++ [(u,v)]) = v⁻¹ * terminal g p * u := by
  simp [terminal, heldProduct, oldProduct, List.map_append, List.prod_append] <;> group

theorem held_edge (g : SU2) (p : List (SU2 × SU2)) (u v : SU2) :
    terminal g p * u * (terminal g (p ++ [(u,v)]))⁻¹ = v := by
  rw [terminal_step]
  group

theorem realize_terminal_left (g k : SU2) (p : List (SU2 × SU2)) :
    terminal ((heldProduct p*k*(heldProduct p)⁻¹)*g) p =
      k * terminal g p := by
  unfold terminal
  group

/-- The single terminal free adjoint entry vanishes under the genuine
    original SU(2) probability Haar of the root, with all old and
    transformed forest paths held. No right-invariance assumption needed. -/
theorem one_open_terminal_haar (p : List (SU2 × SU2)) (a b : Fin 3) :
    (∫ g : SU2, adMatrix (terminal g p) a b ∂gaugeHaar) = 0 := by
  let i : Fin 3 := if a = 0 then 1 else 0
  have hi : i ≠ a := by
    by_cases ha : a = 0
    · simp [i,ha]
    · simpa [i,ha] using (Ne.symm ha)
  let k : SU2 := heldProduct p * axisTurn i * (heldProduct p)⁻¹
  have hshift := integral_mul_left_eq_self (μ := gaugeHaar)
    (fun g : SU2 => adMatrix (terminal g p) a b) k
  change (∫ g : SU2, adMatrix (terminal (k*g) p) a b ∂gaugeHaar) =
    (∫ g : SU2, adMatrix (terminal g p) a b ∂gaugeHaar) at hshift
  have he :
      (fun g : SU2 => adMatrix (terminal (k*g) p) a b) =
        (fun g : SU2 => -adMatrix (terminal g p) a b) := by
    funext g
    change adMatrix (terminal ((heldProduct p*axisTurn i*(heldProduct p)⁻¹)*g) p) a b = _
    rw [realize_terminal_left, axisLeftNeg _ _ _ _ hi]
  rw [he, integral_neg] at hshift
  let z : ℂ := ∫ g : SU2, adMatrix (terminal g p) a b ∂gaugeHaar
  change -z = z at hshift
  have hz : (2 : ℂ) * z = 0 := by
    rw [two_mul]
    calc z + z = -z + z := congrArg (fun x => x + z) hshift.symm
    _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Fixed scalar and fixed terminal tensor at the held edges. The
    actual full measured read has the same conditional zero when its
    root dependence is exactly this one adjoint factor. -/
theorem one_open_terminal_weighted (p : List (SU2 × SU2)) (a : Fin 3)
    (c : ℂ) (v : Fin 3 → ℂ) :
    (∫ g : SU2, c * (∑ b : Fin 3, adMatrix (terminal g p) a b * v b) ∂gaugeHaar) = 0 := by
  let i : Fin 3 := if a = 0 then 1 else 0
  have hi : i ≠ a := by
    by_cases ha : a = 0
    · simp [i,ha]
    · simpa [i,ha] using (Ne.symm ha)
  let k : SU2 := heldProduct p * axisTurn i * (heldProduct p)⁻¹
  let f : SU2 → ℂ := fun g => c * (∑ b : Fin 3, adMatrix (terminal g p) a b * v b)
  have hshift := integral_mul_left_eq_self (μ := gaugeHaar) f k
  have he : (fun g : SU2 => f (k*g)) = (fun g : SU2 => -f g) := by
    funext g
    change c * (∑ b : Fin 3, adMatrix
      (terminal ((heldProduct p*axisTurn i*(heldProduct p)⁻¹)*g) p) a b * v b) =
      -(c * (∑ b : Fin 3, adMatrix (terminal g p) a b * v b))
    rw [realize_terminal_left]
    simp_rw [axisLeftNeg _ _ _ _ hi, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [he, integral_neg] at hshift
  let z : ℂ := ∫ g : SU2, f g ∂gaugeHaar
  change -z = z at hshift
  have hz : (2 : ℂ) * z = 0 := by
    rw [two_mul]
    calc z + z = -z + z := congrArg (fun x => x + z) hshift.symm
    _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

#print axioms basis_unitary
#print axioms basis_det
#print axioms axisConj
#print axioms axisAdjoint
#print axioms axisLeftNeg
#print axioms terminal_step
#print axioms held_edge
#print axioms realize_terminal_left
#print axioms one_open_terminal_haar
#print axioms one_open_terminal_weighted

end ActualMeasuredForestU01432
