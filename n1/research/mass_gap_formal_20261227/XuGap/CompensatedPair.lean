import XuGap.HaarPatches
import XuGap.PairPartitionCap
import XuGap.PairBare
import XuGap.KernelProfiles

/-!
# From one admitted field to a finite lower bound

The same positive factor is removed from both fine integrals.
It may depend on the cutoff, the bare coupling and the ensemble.
The candidate W only enters the marked lower bound.
-/

noncomputable section
open MeasureTheory Matrix Module Set
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) {β : ℝ} {f g : BoxSite n → ℝ}
    {W : BoxGauge n}

theorem PairBoundary.disjoint_patches (hn : Even n) (hf : plusTests f g)
    (hu : 0 < b.faceProduct β W) (hk : markedKernel (b.dirac W) f g) :
    Disjoint (aboveHalf (b.vac β) (b.flat n)) (aboveHalf (b.mark β f g) W) := by
  have ht := (b.mark_pos_iff hn hf W).mpr ⟨hu,hk⟩
  rw [Set.disjoint_left]
  intro U hv hm
  exact (mul_pos ((half_pos (b.flat_pos hn β)).trans hv)
    ((half_pos ht).trans hm)).ne' (b.vac_mark_zero hn hf U)

theorem PairBoundary.compensated (hn : Even n) (hf : plusTests f g)
    (hu : 0 < b.faceProduct β W) (hk : markedKernel (b.dirac W) f g) (u : ℝ) :
    let z := Real.exp (-u)
    let c := patchMass (b.vac β) (b.flat n)
    let d := patchMass (b.mark β f g) W
    let C := flatScale n β
    0 < z*c ∧ z*c ≤ z*b.partition n β ∧ z*b.partition n β ≤ z*C ∧
    0 < z*d ∧ z*d ≤ z*b.numerator β f g ∧
    0 < z*d/(z*C) ∧ z*d/(z*C) ≤ b.pairMean β f g := by
  have hz := Real.exp_pos (-u)
  have hv := patchMass_pos (b.vac_continuous β) (b.flat_pos hn β)
  have hm := patchMass_pos (b.mark_continuous β f g) ((b.mark_pos_iff hn hf W).mpr ⟨hu,hk⟩)
  have ha := patchMass_le (b.vac_continuous β) (b.vac_nonneg hn β) (b.flat n)
  rw [← b.partition_eq] at ha
  have hd : patchMass (b.mark β f g) W ≤ b.numerator β f g :=
    patchMass_le (b.mark_continuous β f g) (b.mark_nonneg hn β hf) W
  refine ⟨mul_pos hz hv, mul_le_mul_of_nonneg_left ha hz.le,
    mul_le_mul_of_nonneg_left (b.partition_cap hn β) hz.le, mul_pos hz hm,
    mul_le_mul_of_nonneg_left hd hz.le, div_pos (mul_pos hz hm) (mul_pos hz (flatScale_pos n β)),?_⟩
  dsimp only
  rw [mul_div_mul_left _ _ hz.ne']
  exact (div_le_div_of_nonneg_right hd (flatScale_pos n β).le).trans (b.mean_lower hn β hf)

theorem PairBoundary.mean_pos_of_profiles (hn : Even n) (hf : plusTests f g)
    (hu : 0 < b.faceProduct β W)
    (hd : finrank ℂ (LinearMap.ker (b.dirac W).mulVecLin) = 4)
    (hl : profileSees (b.dirac W) f) (hr : profileSees (b.dirac W) g) :
    0 < b.pairMean β f g :=
  (b.mean_pos_iff hn β hf).mpr
    ⟨W,hu,(b.charged hu.ne').markedKernel_of_profiles hd hl hr⟩

end XuGap

#print axioms XuGap.PairBoundary.disjoint_patches
#print axioms XuGap.PairBoundary.compensated
#print axioms XuGap.PairBoundary.mean_pos_of_profiles
