import SelectedSector.LogMesh
import SelectedSector.BareBoundary

/-! Sufficient response conditions for β_run on the *original*
fixed-ratio trajectory. Constants may depend on the physical period.
The selected t and the Tuning are the ones used by Schedule.stage. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
variable (A : Schedule p c)

def Schedule.readings (d : D) : Prop :=
  ∃ Cg Cf E : ℝ, ∀ᶠ t in c d,
    Nonempty (StationaryRead (A.mesh t) (A.index d) (A.fit d t) Cg Cf E)

theorem Schedule.beta_run (d : D) (u : K) (hr : A.readings d) :
    Tendsto (fun t => (A.stage d t).reference.beta / Real.log (1 / (A.mesh t).spacing))
      (c d) (𝓝 (3 / Real.pi^2)) := by
  obtain ⟨Cg,Cf,E,h⟩ := hr
  have h₀ := ((tendsto_const_nhds
    (x := |A.x + A.δ - 2*A.κ - 3/Real.pi^2 * Real.log (A.mesh u).n₀| +
      2*Cg + 2*Cf + 8*E)).div_atTop (A.log_limit d)).add ((A.radius_ratio d u).div_const 4)
  rw [zero_div,zero_add] at h₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
  filter_upwards [h] with t ht
  obtain ⟨R⟩ := ht
  have he := R.ratio_error
  rw [(A.constant t u).1] at he
  exact he

#print axioms XuGap.SelectedSector.Schedule.readings
#print axioms XuGap.SelectedSector.Schedule.beta_run
end XuGap.SelectedSector
