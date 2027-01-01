import ExactContacts.SampleRule
import ExactContacts.ChiralVacuum

/-!
# Rank extraction by positive samples, including the singular and mixed sectors
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied LatticeGap LatticeGap.Xi XuGap.MagneticGrid
open XuGap.MagneticFock947 ExactContacts.Marked
variable {n m : ℕ} [NeZero n] {β : ℝ} {D : Op n}
open scoped Classical

omit [NeZero n] in
theorem dimension (D : Op n) : Marked.nullity D ≤ slotCount n := by
  apply (LinearMap.ker D.mulVecLin).finrank_le.trans
  rw [Module.finrank_pi,slotCount_eq]
  exact le_of_eq (by simp [Slot,Site]; ring)

omit [NeZero n] in
theorem chiral_sample (g : GW D chir) (r : Reachable D) (h : slotCount n < m)
    (p q : Point n) :
    sample m 4 (fun z => chiralDifference D z p q) = twoWeight D p q := by
  by_cases a : PureKernel D
  · rw [sample_congr (g:=fun z => z^Marked.nullity D *
        (complement D * (minor (zeroProjection D) p q).re))
        (fun z w _ => chiralDifference_eq g r a w.le p q)]
    by_cases k : Marked.nullity D = 4
    · rw [k,sample_leading (by omega : 0 < m),twoWeight,unitMass,if_pos (show FourPositive D from ⟨k,a⟩)]
    rw [twoWeight,unitMass,if_neg (show ¬ FourPositive D from fun y => k y.1),zero_mul]
    by_cases u : minor (zeroProjection D) p q = 0
    · simp only [u,Complex.zero_re,mul_zero,sample_zero]
    have b := r.rank_needed u
    exact sample_higher (by omega : 4 < Marked.nullity D) ((dimension D).trans_lt h) _
  rw [sample_congr (g:=fun _ => 0) (fun z _ _ => chiralDifference_zero g a z p q),sample_zero,
    twoWeight,unitMass,if_neg (show ¬ FourPositive D from fun y => a y.2),zero_mul]

omit [NeZero n] in
theorem empty_sample (g : GW D chir) (r : Reachable D) (h : slotCount n < m) :
    sample m 0 (fun z => boostedVac D z Fin.elim0) = magnitude D := by
  have e : magnitude D = boostedVac D 0 Fin.elim0 := by
    simp [boostedVac,oneSided,boosted]
  rw [e]
  by_cases a : PureKernel D
  · rw [sample_congr (g:=fun z => z^Marked.nullity D * complement D)
      (fun z w _ => boosted_empty g r a w.le),boosted_empty g r a le_rfl]
    simpa only [zero_add] using
      sample_power (k:=0) ((dimension D).trans_lt h) (complement D)
  rw [sample_congr (g:=fun _ => 0) (fun z _ _ => boosted_zero g a z _),sample_zero,
    boosted_zero g a]

end ExactContacts.Sampling
