import XuGap.SectorOrbits
import XuGap.TimelikeKernel

/-!
# The mass window under an actual boost and a compact time smear

The two constants K (window) and s (boost) are independent. The
choice of the vacuum vector and adjoint vector for a frame is made
once in each sector. Neither vector depends on the level j.
-/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace XuGap

theorem forward_mass {E : ℝ} (he : 0 < E) (k : Momentum) :
    massSquare (forwardBoost E k) = massPolynomial k := by
  obtain ⟨hu,hv⟩ := boost_light E k
  have e : (boostTime E k)^2 - (boostSpace E k 2)^2 = (k 0)^2 - (k 3)^2 := by
    rw [sq_sub_sq,hu,hv]
    field_simp
    ring
  rw [massSquare,forwardBoost,spatial_sq]
  change (boostTime E k)^2 - ((k 1)^2 + (k 2)^2 + (boostSpace E k 2)^2) = _
  unfold massPolynomial
  linarith

def windowBoost (E b : ℝ) (n : ℕ) := boostedInterior E ∩ massSlice b n

theorem windowBoost_image {E : ℝ} (he : 0 < E) (b : ℝ) (n : ℕ) :
    windowBoost E b n = forwardBoost E '' (timelikeCut E ∩
      {k | (b/(n:ℝ)^2)^2 < massPolynomial k ∧ massPolynomial k ≤ b^2}) := by
  ext p
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,hs⟩
    exact ⟨k,⟨hk,by simpa only [massSlice,mem_setOf_eq,forward_mass he] using hs⟩,rfl⟩
  rintro ⟨k,⟨hk,hm⟩,rfl⟩
  exact ⟨⟨k,hk,rfl⟩,by simpa only [massSlice,mem_setOf_eq,forward_mass he] using hm⟩

theorem windowBoost_measurable {E : ℝ} (he : 0 < E) (b : ℝ) (n : ℕ) :
    MeasurableSet (windowBoost E b n) :=
  (boostedInterior_measurable he).inter (slice_measurable b n)

theorem windowBoost_subset {E : ℝ} (he : 0 < E) (hu : E ≤ 1) (b : ℝ) (n : ℕ) :
    windowBoost E b n ⊆ thinBand E ∩ massSlice b n :=
  fun _ hp => ⟨boostedInterior_subset he hu hp.1,hp.2⟩

theorem trial_small {s : ℝ} (hs : 0 < s) :
    ∀ᶠ j in atTop, 0 < s*trialEnergy j ∧ s*trialEnergy j ≤ 1 := by
  have hl : Tendsto (fun j => s*trialEnergy j) atTop (𝓝 0) := by
    simpa only [mul_zero] using trialEnergy_limit.const_mul s
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with j h
  exact ⟨mul_pos hs (trialEnergy_pos j),le_of_lt h⟩

variable {Λ : Type*} {H : Λ → Type*}
    [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    [∀ l, CompleteSpace (H l)] {K s R : ℝ} {n : ℕ}

theorem InteriorFrame.mean_window (B : ∀ l, InteriorFrame (H l))
    (S : SectorOrbits (fun l => (B l).T) R (fun l => (B l).v) (fun l => (B l).w))
    (hK : 0 < K) (hs : 0 < s) (hn : 0 < n) :
    MeanSmall (fun l j =>
      ‖(B l).T.P (windowBoost (s*trialEnergy j) (K*trialEnergy j) n) (B l).b‖ /
        (s*trialEnergy j)) := by
  have h := S.mean_mass hK hs hn
  have a : MeanSmall (fun l j =>
      ‖(B l).T.P (windowBoost (s*trialEnergy j) (K*trialEnergy j) n) (B l).v‖ /
        (s*trialEnergy j)) := by
    apply MeanSmall.of_square
    · exact fun _ j => div_nonneg (norm_nonneg _) (mul_pos hs (trialEnergy_pos j)).le
    refine MeanSmall.compare (fun _ _ => sq_nonneg _) h ?_
    filter_upwards [trial_small hs] with j he
    intro l
    letI := (B l).T.finite (B l).v
    rw [div_pow,← (B l).T.mass _ (windowBoost_measurable he.1 _ _)]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (windowBoost_subset he.1 he.2 _ _)) (sq_nonneg _)
  refine MeanSmall.compare (fun _ j =>
    div_nonneg (norm_nonneg _) (mul_pos hs (trialEnergy_pos j)).le)
    (a.mul (show (0:ℝ) ≤ 2 by norm_num)) ?_
  filter_upwards [trial_small hs] with j he
  intro l
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((B l).remove (windowBoost_measurable he.1 _ _)
    fun _ hp => (boostedInterior_subset he.1 he.2 hp.1).2.1) he.1.le

#print axioms XuGap.forward_mass
#print axioms XuGap.windowBoost_image
#print axioms XuGap.windowBoost_measurable
#print axioms XuGap.windowBoost_subset
#print axioms XuGap.trial_small
#print axioms XuGap.InteriorFrame.mean_window
end XuGap
