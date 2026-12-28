import XuGap.QuartetSupport

/-!
# A continuous local loss bound without dividing by a zero Pfaffian

Use the maximum weighted mass in a discarded neighbourhood. High
concentration on exceptional fields can be paid after integration.
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}
    {I : Type} [Fintype I] [Nonempty I] {f : I → BoxSite n → ℝ} {bad : I → Finset I}

def discardWeight (D : CBlock (FullSlot n)) (f : I → BoxSite n → ℝ)
    (bad : I → Finset I) (i : I) : ℝ :=
  ∑ j ∈ bad i, ∑ x, f j x * ∑ y, twoSiteMark D x y

def discardMax (f : I → BoxSite n → ℝ) (bad : I → Finset I)
    (D : CBlock (FullSlot n)) : ℝ :=
  univ.sup' univ_nonempty (discardWeight D f bad)

theorem discardMax_continuous (f : I → BoxSite n → ℝ) (bad : I → Finset I) :
    Continuous (discardMax f bad) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    continuous_finset_sum _ fun _ _ =>
      continuous_const.mul (continuous_finset_sum _ fun _ _ => twoSiteMark_continuous _ _)

omit [Fintype I] [Nonempty I] in
theorem plusKernel.discard_eq (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    (f : I → BoxSite n → ℝ) (bad : I → Finset I) (i : I) :
    discardWeight D f bad i = (∑ j ∈ bad i, boxWeight f (siteMass K) j) * reducedPf D K := by
  simp only [discardWeight, k.two_site h hn hd, ← sum_mul, k.site_minor_row h hd,
    ← mul_assoc, boxWeight]

theorem chargedOverlap.discard_off (h : chargedOverlap D) (hn : Even n)
    (hd : ¬pureQuartet D) (f : I → BoxSite n → ℝ) (bad : I → Finset I) :
    discardMax f bad D = 0 := by
  simp [discardMax,discardWeight,h.mark_off hn hd]

theorem chargedOverlap.discard_nonneg (h : chargedOverlap D) (hn : Even n)
    (hf : TestPartition f) (bad : I → Finset I) : 0 ≤ discardMax f bad D := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine le_trans ?_ (le_sup' (discardWeight D f bad) (mem_univ i))
  exact sum_nonneg fun j _ => sum_nonneg fun x _ => mul_nonneg (hf.positive j x)
    (sum_nonneg fun y _ => h.two_site_nonneg hn x y)

end XuGap

#print axioms XuGap.discardMax_continuous
#print axioms XuGap.plusKernel.discard_eq
#print axioms XuGap.chargedOverlap.discard_off
#print axioms XuGap.chargedOverlap.discard_nonneg
