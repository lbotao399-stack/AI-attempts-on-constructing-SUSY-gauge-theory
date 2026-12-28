import XuGap.ProjectedSites
import XuGap.ReducedPfaffian

/-!
# Original chiral coefficient equals the projected profile minor

No mode selection, phase, contact or coincident contribution is
absorbed in the cutoff source weight.
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

theorem plusKernel.site_response (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    {x y : BoxSite n} (hxy : x ≠ y) :
    (sitePairPf D x y).re = siteMinor K x y * reducedPf D K := by
  simp only [sitePairPf, Complex.re_sum, siteMinor_sum, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => k.line_response h hn hd ?_
  exact ⟨by simp [plusLabel,hxy],rfl,rfl⟩

theorem plusKernel.profile_response (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    {f g : BoxSite n → ℝ} (hf : plusTests f g) :
    plusPairValue D f g = (∑ x, ∑ y, f x * g y * siteMinor K x y) * reducedPf D K := by
  simp only [plusPairValue,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases he : x = y
  · rw [he,hf.apart,zero_mul,zero_mul,zero_mul]
  rw [k.site_response h hn hd he,← mul_assoc]

theorem plusKernel.partition_response (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    {I : Type} [Fintype I] [DecidableEq I] {bad : I → Finset I}
    {f : I → BoxSite n → ℝ} (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) :
    outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) =
    outsidePairs bad (pairMinor (boxWeight f (siteMass K)) (boxOverlap f (siteOverlap K))) *
      reducedPf D K := by
  simp only [outsidePairs,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [coarse_minor_sum]
  exact k.profile_response h hn hd ⟨hf.positive i,hf.positive j,hs i j (mem_compl.mp hj)⟩

theorem plusKernel.partition_window (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    {I : Type} [Fintype I] [DecidableEq I] {bad : I → Finset I}
    {f : I → BoxSite n → ℝ} (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0)
    {B : I → Finset (BoxSite n)} {ρ : ℝ} (hc : CoversDiscarded bad B f)
    (ht : ∀ x, siteMass K x ≤ ρ) (ha : ∀ i, ((B i).card:ℝ) * ρ ≤ 1/4) :
    7/8 * reducedPf D K ≤ outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) := by
  rw [k.partition_response h hn hd hf hs]
  exact mul_le_mul_of_nonneg_right ((k.site_frame h hd).windows hf hc ht ha)
    (k.reduced_pos h hn).le

end XuGap

#print axioms XuGap.plusKernel.site_response
#print axioms XuGap.plusKernel.profile_response
#print axioms XuGap.plusKernel.partition_response
#print axioms XuGap.plusKernel.partition_window
