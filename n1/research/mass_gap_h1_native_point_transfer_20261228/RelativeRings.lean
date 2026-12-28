import D4Bridge.CoarseShift

/-! At a fixed relative transfer, a real limsup suffices. The coarse
estimate first proves boundedness, which is needed for the real limsup. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : PointForm S.resolution.pieces)

def relativeRing (d t E : ℝ) : ℝ :=
  ‖localRead A centerRing.test E (t*E)‖ / E^d

def SharpAnnuli (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    limsup (relativeRing A d t) (𝓝[>] 0) ≤ C*t^(d-1)

theorem relative_bound {d : ℝ} (hd : 0 ≤ d) (h : SmallAnnuli A d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t E : ℝ, 0 < E → E ≤ 1 → relativeRing A d t E ≤ K := by
  obtain ⟨B,m,hB⟩ := rate_envelope S A d hd (by
    simpa only [pow_zero] using coarse_shift A h 0)
  refine ⟨shellCost centerRing.test * B, mul_nonneg (shellCost_nonneg _) hB.constant, ?_⟩
  intro t E he hu
  rw [relativeRing,div_le_iff₀ (by positivity : 0 < E^d),mul_assoc]
  refine (shellRead_norm centerRing.test (t*E) (A:=fun x => S.transport x (originOp A E)) (fun x => S.transport_bound x (originOp A E))).trans ?_
  exact mul_le_mul_of_nonneg_left (hB.low _ he hu) (shellCost_nonneg _)

theorem relative_sharp {d : ℝ} (hd : 1 ≤ d) (h : SmallAnnuli A d) (b : SharpAnnuli A d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      ∀ᶠ E in 𝓝[>] (0:ℝ), relativeRing A d t E ≤ K*t^(d-1) := by
  obtain ⟨B,hB,hb⟩ := relative_bound A (by linarith) h
  obtain ⟨C,hC,hc⟩ := b
  refine ⟨B+C+1,by positivity,?_⟩
  intro t ht
  have hu : (𝓝[>] (0:ℝ)).IsBoundedUnder (· ≤ ·) (relativeRing A d t) :=
    ⟨B,small_energy.mono fun E hE => hb t E hE.1 hE.2⟩
  rcases le_total t 1 with u|u
  · have lt : C*t^(d-1) < (B+C+1)*t^(d-1) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    exact (eventually_lt_of_limsup_lt ((hc t ht u).trans_lt lt) hu).mono fun _ k => k.le
  · filter_upwards [small_energy] with E hE
    apply (hb t E hE.1 hE.2).trans
    exact le_mul_of_one_le_right hB (Real.one_le_rpow u (by linarith : 0 ≤ d-1)) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+C+1) (by positivity))

#print axioms XuGap.NativeSchwartz.relativeRing
#print axioms XuGap.NativeSchwartz.SharpAnnuli
#print axioms XuGap.NativeSchwartz.relative_bound
#print axioms XuGap.NativeSchwartz.relative_sharp
end XuGap.NativeSchwartz
