import OrderedDescent

/-!
# Angular integration of a finite Wilson truncation

The coefficient functions may diverge in the radial parameter.
Only the integrated norm of the remainder must tend to zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (A : ℝ → Momentum → E)
    (c : Fin n → ℝ → Momentum → ℂ) (v : Fin n → E)

def angular_error : Prop :=
  ∃ r : ℝ → Momentum → ℝ,
    Tendsto (fun t => ∫ a, r t a ∂direction_law) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, Integrable (r t) direction_law ∧
      ∀ᵐ a ∂direction_law, ‖A t a - ∑ k, c k t a • v k‖ ≤ r t a

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem angular_power {C δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t in atTop, ∀ᵐ a ∂direction_law,
       ‖A t a - ∑ k, c k t a • v k‖ ≤ C * Real.exp (-δ*t)) :
    angular_error A c v := by
  letI := direction_prob
  refine ⟨fun t _ => C * Real.exp (-δ*t), ?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => -δ*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hd)).mpr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul C
  filter_upwards [h] with t ht
  exact ⟨integrable_const _,ht⟩

theorem angular_truncation
    (hm : ∀ t, AEStronglyMeasurable (A t) direction_law)
    (hc : ∀ᶠ t in atTop, ∀ k, Integrable (c k t) direction_law)
    (h : angular_error A c v) :
    (∀ᶠ t in atTop, Integrable (A t) direction_law) ∧
    Tendsto (fun t => (∫ a, A t a ∂direction_law) -
      ∑ k, (∫ a, c k t a ∂direction_law) • v k) atTop (𝓝 0) := by
  obtain ⟨r,hr,b⟩ := h
  have a : ∀ᶠ t in atTop, Integrable (A t) direction_law ∧
      ‖(∫ a, A t a ∂direction_law) - ∑ k, (∫ a, c k t a ∂direction_law) • v k‖ ≤
        ∫ a, r t a ∂direction_law := by
    filter_upwards [hc,b] with t ht hb
    let k := fun a => ∑ j, c j t a • v j
    have hi (j : Fin n) (_ : j ∈ Finset.univ) : Integrable (fun a => c j t a • v j) direction_law :=
      (ht j).smul_const _
    have hk : Integrable k direction_law := integrable_finset_sum Finset.univ hi
    have ha : Integrable (A t - k) direction_law :=
      hb.1.mono' ((hm t).sub hk.aestronglyMeasurable) hb.2
    have hx : Integrable (A t) direction_law := by simpa only [sub_add_cancel] using ha.add hk
    have eq : (∫ a, k a ∂direction_law) = ∑ j, (∫ a, c j t a ∂direction_law) • v j := by
      unfold k
      rw [integral_finset_sum _ hi]
      simp only [integral_smul_const]
    refine ⟨hx,?_⟩
    rw [← eq,← integral_sub hx hk]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae ha.norm hb.1 hb.2)
  exact ⟨a.mono fun _ h => h.1,squeeze_zero_norm' (a.mono fun _ h => h.2) hr⟩

#print axioms XuGap.EnergyUnits.angular_power
#print axioms XuGap.EnergyUnits.angular_truncation
end EnergyUnits
end XuGap
