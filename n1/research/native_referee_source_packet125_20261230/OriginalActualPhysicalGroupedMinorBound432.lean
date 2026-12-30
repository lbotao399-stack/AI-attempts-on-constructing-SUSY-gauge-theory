import OriginalActualPhysicalModeCap432
import Mathlib.Analysis.Real.Sqrt

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder
open Matrix U08Rect
noncomputable section
variable {r n:ℕ}

def actualPhysicalLabelD (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(A:ModeKey n r)(S:Finset (Fin (r*2))):ℝ:=
  (pairedLabelCoeff (physicalDoubledRows (physicalModeRows U (modeRepresentative A))) S).re

theorem actualPhysicalLabelD_nonneg (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(A:ModeKey n r)(S:Finset (Fin (r*2))):
    0≤actualPhysicalLabelD U A S:=
  (Complex.nonneg_iff.mp (pairedLabelCoeff_nonneg _ (actualPhysicalDoubledRows_rect _) S)).1

theorem actualPhysicalLabelD_card (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(A:ModeKey n r)(S:Finset (Fin (r*2)))(h:S.card≠r):
    actualPhysicalLabelD U A S=0:=by
  unfold actualPhysicalLabelD
  rw [pairedLabelCoeff_card _ _ h,Complex.zero_re]

def actualPhysicalSelectedMinor (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(e:PIndex r≃Fin (r*2))(A:ModeKey n r):ℂ:=
  ((physicalModeRows U (modeRepresentative A)).submatrix e id).det

private theorem sqrt_sum_le_sum_sqrt {I:Type*} (s:Finset I)(g:I→ℝ)(hg:∀i,0≤g i):
    Real.sqrt (∑i∈s,g i) ≤ ∑ i∈s,Real.sqrt (g i):=by
  have h:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=s) (f:=fun i=>Real.sqrt (g i))
    (fun i _=>Real.sqrt_nonneg _)
  simp_rw [Real.sq_sqrt (hg _)] at h
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _=>hg i)]

theorem actualPhysicalSelectedMinor_pointwise (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(e:PIndex r≃Fin (r*2))(A:ModeKey n r):
    ‖actualPhysicalSelectedMinor U e A‖ ≤ Real.sqrt ((r*2).factorial:ℝ)*
       ∑ S:Finset (Fin (r*2)),Real.sqrt (actualPhysicalLabelD U A S*actualPhysicalLabelD U A (Finset.univ\S)):=by
  classical
  have h:=actualPhysicalLiteralMinor (physicalModeRows U (modeRepresentative A)) e
  change Complex.normSq (actualPhysicalSelectedMinor U e A) ≤ ((r*2).factorial:ℝ)*
      ∑ S:Finset (Fin (r*2)),actualPhysicalLabelD U A S*actualPhysicalLabelD U A (Finset.univ\S) at h
  rw [Complex.normSq_eq_norm_sq] at h
  have h':=Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_mul (by positivity)] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left
    (sqrt_sum_le_sum_sqrt _ _ (fun S=>mul_nonneg (actualPhysicalLabelD_nonneg U A S) (actualPhysicalLabelD_nonneg U A (Finset.univ\S)))) (Real.sqrt_nonneg _))

/-- Complete whole paired-mode label sum with fixed-degree factorial bound.
This is the literal original full grouped spectral minor, before expectation;
there is no separate independent mode or height mask for each slot. -/
theorem actualPhysicalGroupedMinorBound (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(e:PIndex r≃Fin (r*2)):
    ∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,‖actualPhysicalSelectedMinor U e A‖ ≤
      Real.sqrt ((r*2).factorial:ℝ)*
      ∑ S:Finset (Fin (r*2)),
        Real.sqrt (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,actualPhysicalLabelD U A S)*
        Real.sqrt (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,actualPhysicalLabelD U A (Finset.univ\S)):=by
  classical
  let K:Finset (ModeKey n r):=(actualKeys (ι:=Fin r) (κ:=Fin n)).attach
  change ∑ A∈K,‖actualPhysicalSelectedMinor U e A‖ ≤ _
  calc
    _ ≤ ∑ A∈K,Real.sqrt ((r*2).factorial:ℝ)*
        ∑ S:Finset (Fin (r*2)),Real.sqrt (actualPhysicalLabelD U A S*actualPhysicalLabelD U A (Finset.univ\S)):=
          Finset.sum_le_sum (fun A _=>actualPhysicalSelectedMinor_pointwise U e A)
    _ = Real.sqrt ((r*2).factorial:ℝ)*
        ∑ S:Finset (Fin (r*2)),∑ A∈K,Real.sqrt (actualPhysicalLabelD U A S*actualPhysicalLabelD U A (Finset.univ\S)):=by
          rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ :=by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Finset.sum_le_sum
      intro S _
      simp_rw [Real.sqrt_mul (actualPhysicalLabelD_nonneg U _ _)]
      exact Real.sum_sqrt_mul_sqrt_le K (fun A=>actualPhysicalLabelD_nonneg U A S) (fun A=>actualPhysicalLabelD_nonneg U A (Finset.univ\S))

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.actualPhysicalLabelD_nonneg
#print axioms OriginalActualPairedGram432.actualPhysicalLabelD_card
#print axioms OriginalActualPairedGram432.actualPhysicalSelectedMinor_pointwise
#print axioms OriginalActualPairedGram432.actualPhysicalGroupedMinorBound
