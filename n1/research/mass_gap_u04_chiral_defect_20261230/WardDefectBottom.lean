import XuGap.WardDefectVacuum
import XuGap.WardDefectMultiplicity

/-!
# Index multiplicity on the literal massive kernel
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
namespace XuGap.WardDefect

theorem no_border {I : Type*} [Fintype I] (A : Matrix I I ℂ) (X Y : Matrix (Fin 0) I ℂ) :
    missing (pad A X Y) = missing A := by
  let e := (Equiv.sumEmpty I (Fin 0)).symm
  have he : (pad A X Y).submatrix e e = A := rfl
  have h := Matrix.rank_submatrix (pad A X Y) e e
  rw [he] at h
  rw [missing,missing,h,Fintype.card_congr e]

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig) (m : ℝ)

theorem index_bottom (hu : gaugeDensity r.beta U ≠ 0) (hm : 0 ≤ m) :
    (indexValue r U).natAbs ≤ (Finset.univ.filter fun i => singular (kernel U m) i = m).card := by
  apply le_trans _ (mass_count r.beta U m hu hm)
  have h := count_mismatch r U m (k := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    hu (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa only [defect,no_border,mismatch,Fintype.sum_empty,sub_zero] using h

#print axioms XuGap.WardDefect.no_border
#print axioms XuGap.WardDefect.index_bottom

end XuGap.WardDefect
