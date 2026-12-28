import D4Bridge.ShiftRadii

/-! An ordinary small-energy estimate on the annuli and disappearance
of the central multiplier give every fixed-height coarse estimate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : PointForm S.resolution.pieces)

def SmallAnnuli (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b, 0 < b → b ≤ 1/8 →
    Tendsto (fun k => localRead A centerTest.test b (shrinkingTransfer b k)) atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖localRead A centerRing.test b (t*b)‖ ≤ C*b^d*t^((3:ℝ)/2)

theorem shrink_product (b : ℝ) (k : ℕ) :
    shrinkingTransfer b k = shrinkingTransfer 1 k * b := by
  simp only [shrinkingTransfer,one_mul,mul_comm b]

theorem coarse_shift {d : ℝ} (h : SmallAnnuli A d) (p : ℕ) :
    CoarseRings atTop (cutOrbit S dyadicEnergy (rateArray S dyadicEnergy A d) (4^p)) := by
  obtain ⟨C,hC,h⟩ := h
  let n := 4^p
  have hn : 0 < (n:ℕ) := by unfold n; positivity
  refine ⟨C * (n:ℝ)^d, by positivity, ?_⟩
  filter_upwards [low_heights n hn] with i hi
  obtain ⟨hz,hb⟩ := h _ hi.1 hi.2
  constructor
  · have hm : StrictMono (fun k : ℕ => p+k) := fun _ _ h => Nat.add_lt_add_left h p
    have ht := (hz.comp hm.tendsto_atTop).const_smul
      (↑((dyadicEnergy i)^(-d)) : ℂ)
    rw [smul_zero] at ht
    refine ht.congr' (Eventually.of_forall (fun k => ?_))
    simp only [Function.comp_apply,deepRead,transfer_units,radii_shift (dyadicEnergy i) p k,n]
  · intro k
    rw [transfer_units_norm _ _ _ _ _ _ _ (dyadic_pos i),radii_shift (dyadicEnergy i) p k,shrink_product]
    apply local_scaled d (dyadicEnergy i) n (dyadic_pos i) (by positivity) C _ _ hC
      (radii_bound p k)
    exact hb _ (shrinkingTransfer_pos zero_lt_one _) (shrinkingTransfer_le _)

#print axioms XuGap.NativeSchwartz.SmallAnnuli
#print axioms XuGap.NativeSchwartz.shrink_product
#print axioms XuGap.NativeSchwartz.coarse_shift
end XuGap.NativeSchwartz
