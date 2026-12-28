import D4Bridge.Transfer
import XuGap.ActualNativeDensity
import XuGap.ActualNativeTestContinuity

/-!
# Native short tests on the physical low band

The original sequence carries a fixed, test-independent array of operators
for the doubly truncated point field. Only input cutoff two is used for
the identification and cost of the test column. The rapid bound is used
when passing to the field on the smooth domain.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (hp : ∀ i, 0 < e i)
    (B : SpaceTest → NativeCutBlocks S e)
    (ha : ∀ f g l m i, (B (f+g)).data l m i = (B f).data l m i + (B g).data l m i)
    (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i = c • (B f).data l m i)
    (P : SpaceTest → ℝ) (hP : Continuous P) (hP0 : P 0 = 0)
    (hcost : ∀ f l i, ‖(B f).data l 2 i‖ ≤ P f)
    (D : ℕ → ℕ → H →L[ℂ] H)
    (hread : ∀ (f : SpaceTest) (l i : ℕ), (B f).data l 2 i =
      ∫ x, f x • (wave S (e i*l) (e i)⁻¹ x * D l i * wave S (e i*2) (-(e i)⁻¹) x))

include hp hP hP0 hcost hread in
/-- The analytic uniqueness and null-test space are discharged by cone
density on Schwartz space and physical finite-grid transfer. -/
theorem short_column (x : Hilbert U S e he) (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε)
    (g : SpaceTest) :
    ∃ f : SpaceTest, tsupport f ⊆ ball 0 η ∧
      ‖nativeTestColumn U S e he B ha hs 2 x g - nativeTestColumn U S e he B ha hs 2 x f‖ < ε := by
  refine local_approx time_axis_norm (nativeTestColumn U S e he B ha hs 2 x)
    (nativeTestColumn_continuous U S e he B ha hs 2 x P hP hP0 hcost) ?_ η hη g ε hε
  intro h hc hm
  apply nativeTestColumn_zero
  intro l i
  rw [hread]
  exact transfer_zero S (e i) (hp i) (e i*l) (mul_nonneg (he _) (Nat.cast_nonneg _))
    (D l i) h hc hm

variable (p : SpaceTest → ℕ)
    (hB : ∀ f : SpaceTest, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p f)/(1+|(j:ℝ)-k|)^N)

include ha hs hP hP0 hcost hread in
/-- The output norm sees the full column. There is no projection after
the field acts and no uniformity over the input unit sphere. -/
theorem short_field (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x = (x:Hilbert U S e he))
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) (g : SpaceTest) :
    ∃ f : SpaceTest, tsupport f ⊆ ball 0 η ∧
      ‖(nativeFieldAct U S e he hp (B g) (p g) (hB g) x : Hilbert U S e he) -
        nativeFieldAct U S e he hp (B f) (p f) (hB f) x‖ < ε := by
  obtain ⟨f,hf,ht⟩ := short_column U S e he hp B ha hs P hP hP0 hcost D hread x η ε hη hε g
  simp_rw [nativeTestColumn_low_agree U S e he B ha hs hp p hB x hx] at ht
  exact ⟨f,hf,ht⟩

#print axioms XuGap.NativeSchwartz.short_column
#print axioms XuGap.NativeSchwartz.short_field

end XuGap.NativeSchwartz
