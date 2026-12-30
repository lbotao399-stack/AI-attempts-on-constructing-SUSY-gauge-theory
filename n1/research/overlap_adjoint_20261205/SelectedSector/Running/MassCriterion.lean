import SelectedSector.BareLimit
import SelectedSector.PlateauDecay

/-! The geometric price is necessary and sufficient when the
coupling runs. This distinguishes mere convergence of the residual
mass from convergence after every fixed power of the inverse coupling. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
variable (A : Schedule p c)

theorem Schedule.equal_power (d : D) (t : K) (r : ℕ) :
    (A.stage d t).mass / (A.mesh t).spacing * (A.stage d t).reference.beta^r =
      (A.mesh t).logCost r *
        ((A.stage d t).reference.beta / Real.log (1 / (A.mesh t).spacing))^r := by
  change (A.stage d t).mass / (A.stage d t).reference.spacing * _ = _
  rw [(A.tuned d t).2.1,Mesh.logCost,mul_assoc,← mul_pow,
    mul_div_cancel₀ _ (A.mesh t).log_pos.ne']

theorem Schedule.mass_iff (d : D) (u : K) (hr : A.readings d) (r : ℕ) :
    Tendsto (fun t => (A.stage d t).mass / (A.mesh t).spacing *
      (A.stage d t).reference.beta^r) (c d) (𝓝 0) ↔
    Tendsto (fun t => (A.mesh t).logCost r) (c d) (𝓝 0) := by
  have h := (A.beta_run d u hr).pow r
  constructor
  · intro hm
    have he := hm.div h (by positivity)
    rw [zero_div] at he
    refine he.congr' (Eventually.of_forall fun t => ?_)
    have hβ : 0 < (A.stage d t).reference.beta := (A.fit d t).bare_pos
    simp only [Pi.div_apply]
    rw [A.equal_power,mul_div_cancel_right₀ _ (pow_pos
      (div_pos hβ (A.mesh t).log_pos) _).ne']
  · intro hg
    have he := hg.mul h
    rw [zero_mul] at he
    exact he.congr' (Eventually.of_forall fun t => (A.equal_power d t r).symm)

#print axioms XuGap.SelectedSector.Schedule.equal_power
#print axioms XuGap.SelectedSector.Schedule.mass_iff
end XuGap.SelectedSector
