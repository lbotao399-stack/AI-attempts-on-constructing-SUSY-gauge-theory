import XuGap.TransportProbeFloor

/-! Separate the two real parts without assuming reflection of the extraction. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)
variable {J : ℕ} {A B : ℂ} {D E : ℝ}

def rayPrice (J : ℕ) (D E : ℝ) := barrier J D + 2*(E + rayLoss J rayShift)

theorem ray_scaled :
    Real.exp rayShift ^ 2 = 2 ∧ Real.exp (-rayShift) ^ 2 = 1/2 := by
  have hp : Real.exp rayShift ^ 2 = 2 := by
    rw [rayShift, Real.exp_half, Real.exp_log (by norm_num : (0:ℝ) < 2),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨hp, by rw [Real.exp_neg, inv_pow, hp, one_div]⟩

theorem separate {a b K H : ℝ} (hk : 0 ≤ K) (hs : a+b ≤ K)
    (hp : -H ≤ a-b/2) (hn : -H ≤ b-a/2) :
    |a| ≤ K+2*H ∧ |b| ≤ K+2*H := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [hk,hs,hp,hn]

theorem phase_cap (hm : 0 < m) (hw : 1/2 ≤ window r m (segment J))
    (hd : 0 ≤ D) (hz : sampleBounds r m A B D (spacing J) (tones J)) :
    A.re + B.re ≤ barrier J D := by
  obtain ⟨a, _, ha⟩ := window_witness r m hm (segment J) _ ((atom_margin J).trans_le hw)
  exact detected_bound r m hm (tones_pos J) (floor_pos J) (floor_small J)
    (spacing_pos J) (arc_limit J) hd ha (all_projections r m hm hz a)

theorem real_parts (hm : 0 < m) (hw : 1/2 ≤ window r m (segment J))
    (hd : 0 ≤ D) (hz : sampleBounds r m A B D (spacing J) (tones J))
    (hp : residual r m A B 1 E rayShift)
    (hn : residual r m A B 1 E ((-rayShift:ℝ):ℂ)) :
    |A.re| ≤ rayPrice J D E ∧ |B.re| ≤ rayPrice J D E := by
  refine separate (barrier_nonneg J hd) (phase_cap r m hm hw hd hz) ?_ ?_
  · have h := lower_quadratic r m hm hw hp
    rw [quadratic, ray_scaled.1, ray_scaled.2] at h
    linarith only [h]
  · have h := lower_quadratic r m hm hw hn
    rw [quadratic, neg_neg, ray_scaled.2, ray_scaled.1, rayLoss, abs_neg] at h
    unfold rayLoss
    linarith only [h]

#print axioms XuGap.LocalIndex.rayPrice
#print axioms XuGap.LocalIndex.ray_scaled
#print axioms XuGap.LocalIndex.separate
#print axioms XuGap.LocalIndex.phase_cap
#print axioms XuGap.LocalIndex.real_parts

end XuGap.LocalIndex
end
