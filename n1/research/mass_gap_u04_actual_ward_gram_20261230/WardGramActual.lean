import XuGap.WardGramBorder
import XuGap.VacuumSign

/-!
# Bordered formula on the admitted physical regulator through zero mass

At fixed links and fixed test rows take the mass to zero. There is
no inverse in the resulting equality. The weighted statement covers
all original links, including the zero gauge density locus.
-/

noncomputable section
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardGram

variable {N k n : ℕ} [NeZero n]

theorem continuous_border (f : Rows N k) {A : ℝ → Kernel N} (ha : Continuous A) :
    Continuous fun m => (border (A m) f).det := by
  apply Continuous.matrix_det
  apply continuous_matrix
  rintro (i|i) (j|j)
  · change Continuous fun a => A a i j
    exact (continuous_apply j).comp ((continuous_apply i).comp ha)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

def kernel (U : Config n) (m : ℝ) : Kernel (slotCount n) :=
  orderedMatrix (majoranaMatrix U m)

def augmented (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ) :=
  border (kernel U m) (orderRows f)

theorem continuous_kernel (U : Config n) : Continuous (kernel U) := by
  apply continuous_matrix
  intro i j
  change Continuous fun a => majoranaMatrix U a ((slotOrder n).symm i) ((slotOrder n).symm j)
  exact (continuous_apply _).comp ((continuous_apply _).comp (mass_continuous U))

attribute [local instance] slot_nonzero

theorem live_square (β : ℝ) (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) :
    fieldWord U m k f ^ 2 = (augmented U m f).det := by
  have hw : Continuous (fun t => fieldWord U t k f ^ 2) :=
    (orderedWord_continuous _ _ (kernel U) (fun _ => orderRows f)
      (continuous_kernel U) continuous_const).pow 2
  have hd : Continuous (fun t => (augmented U t f).det) :=
    continuous_border _ (continuous_kernel U)
  have h : m ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi,Set.mem_Ici]
  apply closure_minimal _ (isClosed_eq hw hd) h
  intro x hx
  have s : Skew (kernel U x) := skew_majorana β U x ha
  have hu := (pfaffian_ne_iff _ (slot_even n) s).mp (vacuum_nonzero β U x e ha hx)
  exact rows_border _ (orderRows f) (slot_even n) s hu

theorem weighted_square (β : ℝ) (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (e : Even n) (hm : 0 ≤ m) :
    ((gaugeDensity β U:ℂ) * fieldWord U m k f) ^ 2 =
      (gaugeDensity β U:ℂ)^2 * (augmented U m f).det := by
  by_cases h : gaugeDensity β U = 0
  · simp [h]
  rw [mul_pow, live_square β U m f e h hm]

#print axioms XuGap.WardGram.continuous_border
#print axioms XuGap.WardGram.kernel
#print axioms XuGap.WardGram.augmented
#print axioms XuGap.WardGram.continuous_kernel
#print axioms XuGap.WardGram.live_square
#print axioms XuGap.WardGram.weighted_square

end XuGap.WardGram
