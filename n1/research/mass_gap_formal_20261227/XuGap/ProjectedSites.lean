import XuGap.SiteProjection
import XuGap.ModeMinor
import XuGap.MagneticBoxes

/-!
# Exact fine site masses and the profile partition
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

def siteMinor (K : CBlock (FullSlot n)) := pairMinor (siteMass K) (siteOverlap K)

omit [NeZero n] in
theorem siteMinor_sum (K : CBlock (FullSlot n)) (x y : BoxSite n) :
    siteMinor K x y = ∑ a, ∑ b, lineMinor K (plusLabel x a) (plusLabel y b) := by
  unfold siteMinor lineMinor pairMinor siteMass siteOverlap
  rw [sum_mul]
  simp only [mul_sum,sum_sub_distrib]

theorem plusKernel.site_minor_nonneg (k : plusKernel D K) (h : chargedOverlap D)
    (x y : BoxSite n) : 0 ≤ siteMinor K x y := by
  rw [siteMinor_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => k.minor_nonneg h _ _

theorem plusKernel.site_minor_row (k : plusKernel D K) (h : chargedOverlap D)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    (x : BoxSite n) : ∑ y, siteMinor K x y = siteMass K x := by
  simp only [siteMinor,pairMinor,sum_sub_distrib,← mul_sum,k.site_total h hd,k.site_bessel h]
  ring

theorem plusKernel.site_frame (k : plusKernel D K) (h : chargedOverlap D)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) :
    FrameMass (siteMass K) (siteOverlap K) where
  positive _ := sum_nonneg fun _ _ => k.mass_nonneg _
  mass := by rw [k.site_total h hd]; norm_num
  overlap _ _ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => lineOverlap_nonneg _ _ _
  bessel x := (k.site_bessel h x).le

theorem plusKernel.site_comm (k : plusKernel D K) (h : chargedOverlap D)
    (x y : BoxSite n) : siteMinor K x y = siteMinor K y x := by
  have he : siteOverlap K x y = siteOverlap K y x := by
    unfold siteOverlap
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => k.overlap_comm h _ _
  unfold siteMinor pairMinor
  rw [he, mul_comm]

theorem coarse_minor_sum {I : Type} [Fintype I] (f : I → BoxSite n → ℝ)
    (K : CBlock (FullSlot n)) (i j : I) :
    pairMinor (boxWeight f (siteMass K)) (boxOverlap f (siteOverlap K)) i j =
      ∑ x, ∑ y, f i x * f j y * siteMinor K x y := by
  unfold siteMinor pairMinor boxOverlap boxWeight
  rw [sum_mul]
  simp only [mul_sum,← sum_sub_distrib,mul_sub]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

end XuGap

#print axioms XuGap.siteMinor_sum
#print axioms XuGap.plusKernel.site_minor_nonneg
#print axioms XuGap.plusKernel.site_minor_row
#print axioms XuGap.plusKernel.site_frame
#print axioms XuGap.plusKernel.site_comm
#print axioms XuGap.coarse_minor_sum
