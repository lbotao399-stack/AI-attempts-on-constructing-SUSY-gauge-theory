import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! A possibly different integrable majorant at each accuracy suffices.
The local condition need not be jointly measurable in its witnesses. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ChargeLimit
variable {S : Type*} [MeasurableSpace S] {P : Measure S}

theorem mean_to_point {C : S → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : S → ℝ, (∀ s, 0 ≤ b s) ∧ Integrable b P ∧
      (∫ s, b s ∂P) ≤ ε ∧ ∀ᵐ s ∂P, C s (b s)) :
    ∀ᵐ s ∂P, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, r < ε ∧ C s r := by
  choose b hn hb hi hc using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  let g (s : S) := ⨅ n, b n s
  have hp (s : S) : 0 ≤ g s := le_ciInf fun n => hn n s
  have hl (n : ℕ) (s : S) : g s ≤ b n s :=
    ciInf_le (show BddBelow (Set.range fun j => b j s) from
      ⟨0,by rintro _ ⟨j,rfl⟩; exact hn j s⟩) n
  have hg : Integrable g P := by
    apply (hb 0).mono' (AEMeasurable.iInf (fun n => (hb n).aemeasurable)).aestronglyMeasurable
    exact Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (hp s)]; exact hl 0 s
  have hz : (∫ s, g s ∂P) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hp)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    exact Eventually.of_forall fun n => (integral_mono hg (hb n) (hl n)).trans (hi n)
  have ha := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp) hg).mp hz
  filter_upwards [ha,ae_all_iff.mpr hc] with s hs he
  intro ε hε
  by_contra! hn
  have hge : ε ≤ g s := le_ciInf fun n => le_of_not_gt fun hlt => hn (b n s) hlt (he n)
  exact hε.not_ge (hge.trans (show g s = 0 from hs).le)

end ChargeLimit
