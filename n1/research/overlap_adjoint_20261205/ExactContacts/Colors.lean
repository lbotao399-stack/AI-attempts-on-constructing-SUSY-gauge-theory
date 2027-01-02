import ExactContacts.FourModes
import LatticeGap.Xi.Nodes
import XuGap.ActualU1AdjointAlgebraU01

/-! # The colour sum is unchanged by descent, before taking the expectation -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

open XuGap.ActualU1AdjointAlgebraU01

theorem orthogonal (u : SU2) (i j : Fin 3) :
    (∑ k, (adjColor u k i : ℂ) * (adjColor u k j : ℂ)) = if i = j then 1 else 0 := by
  have t := congrArg (fun A => A i j) (adjoint_unitaryL u)
  simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.star_apply,adMatrix] using t

theorem descend_pair {A : Type} [Ring A] [Algebra ℂ A] (u : SU2) (x y : Fin 3 → A) :
    (∑ k, (∑ i, (adjColor u k i : ℂ) • x i) * (∑ j, (adjColor u k j : ℂ) • y j)) =
      ∑ i, x i * y i := by
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,orthogonal,ite_smul]

variable [NeZero n]

theorem cover_row (a : ℝ) (U : Config n) (y : Site (2*n)) (α : Fin 4) (i : Fin 3) :
    letters (Magnetic.polyAt a U y (FreeAlgebra.ι ℂ (Letter.gluino [] α,i))) =
      ((a ^ (-(3 : ℝ)/2) : ℝ) : ℂ) •
        ∑ j, (adjColor (Magnetic.twist y) i j : ℂ) • slot (Magnetic.fold y,α,j) := by
  have e : Magnetic.coverFactor (Magnetic.lift U) y (Letter.gluino [] α,i) =
      FreeAlgebra.ι ℂ (y,α,i) := by simp [Magnetic.coverFactor,Magnetic.coverDiffs,
        LatticeGap.row,Matrix.one_apply]
  simp only [Magnetic.polyAt,AlgHom.comp_apply,FreeAlgebra.lift_ι_apply,e,map_smul,
    Magnetic.down,map_sum,read_slot,Letter.weight,List.length_nil]
  norm_num

theorem scale_squared {a : ℝ} (ha : 0 < a) :
    ((a ^ (-(3 : ℝ)/2) : ℝ) : ℂ) * ((a ^ (-(3 : ℝ)/2) : ℝ) : ℂ) =
      ((a ^ (-3 : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul,← Real.rpow_add ha]
  norm_num

theorem doublet {a : ℝ} (ha : 0 < a) (U : Config n) (y : Site (2*n)) (α β : Fin 4) :
    (∑ i, letters (Magnetic.polyAt a U y (FreeAlgebra.ι ℂ (Letter.gluino [] α,i))) *
      letters (Magnetic.polyAt a U y (FreeAlgebra.ι ℂ (Letter.gluino [] β,i)))) =
      ((a ^ (-3 : ℝ) : ℝ) : ℂ) • ∑ i, slot (Magnetic.fold y,α,i) * slot (Magnetic.fold y,β,i) := by
  simp only [cover_row,smul_mul_smul_comm,scale_squared ha,← Finset.smul_sum]
  exact congrArg _ (descend_pair (Magnetic.twist y)
    (fun i => slot (Magnetic.fold y,α,i)) (fun i => slot (Magnetic.fold y,β,i)))

end ExactContacts.Marked
