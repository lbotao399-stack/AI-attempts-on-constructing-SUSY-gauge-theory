import XuGap.ClockMesh

/-!
# Uniform convergence of the interval waves at fixed time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

variable {j : ℕ} (b : SliceClock j)

theorem SliceClock.bin_measurable (n : ℕ) : Measurable (b.bin n) :=
  (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable.comp
    (measurable_const.mul (b.measurable.sub measurable_const))

theorem SliceClock.mesh_bounded (n : ℕ) (t : ℝ) :
    BoundedSymbol (fun p => timePhase (SliceClock.node j n (b.bin n p)) t) := by
  have hm : Measurable (fun i => timePhase (SliceClock.node j n i) t) :=
    measurable_of_countable _
  exact ⟨hm.comp (b.bin_measurable _),1,fun _ => (timePhase_norm _ _).le⟩

theorem SliceClock.wave_limit (t : ℝ) :
    Tendsto (fun n => (b.simple S).wave n t) atTop (𝓝 (b.group S t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hm.const_mul (2*‖t‖)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [b.simple_eval,SliceClock.group,← S.sub (b.mesh_bounded n t) (b.phase_bounded t)]
  apply S.cost ((b.mesh_bounded n t).diff (b.phase_bounded t))
  intro p
  exact (phase_mesh_error _ _ _).trans (mul_le_mul_of_nonneg_left
    (b.bin_near n p) (by positivity))

def SliceClock.interval : IntervalGroup H j where
  toSimpleEnergy := b.simple S
  actual := b.group S
  contract n t := by
    rw [b.simple_eval]
    exact S.cost (b.mesh_bounded _ _) _ (fun _ => (timePhase_norm _ _).le)
  realize := b.wave_limit S

#print axioms XuGap.SliceClock.bin_measurable
#print axioms XuGap.SliceClock.mesh_bounded
#print axioms XuGap.SliceClock.wave_limit

end XuGap
