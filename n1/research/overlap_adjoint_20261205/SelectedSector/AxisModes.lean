import SelectedSector.StepModes

/-! Recover the exact closed cut of any original momentum component.
On each fixed momentum the alias-free interval eventually contains
the phase. No uniform frequency bound is imposed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


theorem Modes.offset (j : Fin 4) (t d : ℝ) :
    Modes (fun p => timePhase (component j p - d) t) := by
  have h : (fun p => timePhase (component j p - d) t) =
      (fun p => timePhase (-d) t * translationWave (t • coordinateAxis j) p) := by
    funext p
    rw [axis_wave,timePhase,timePhase,timePhase,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  exact (Modes.const _).mul (Modes.wave _)

theorem Modes.sine (j : Fin 4) (t d : ℝ) :
    Modes (fun p => (Real.sin (t*(component j p-d)):ℂ)) := by
  have h := ((Modes.offset j (-t) d).sub (Modes.offset j t d)).mul
    (Modes.const (Complex.I/2))
  convert h using 1
  funext p
  rw [Complex.ofReal_sin,Complex.sin,timePhase,timePhase,neg_mul t,Complex.ofReal_neg,neg_mul]
  ring

theorem sine_sign (x : ℝ) : ∀ᶠ n : ℕ in atTop,
    Real.sin ((1/((n:ℝ)+1))*x) ≤ 0 ↔ x ≤ 0 := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)*x) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const x
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with n hn
  constructor
  · intro h
    by_contra! hx
    exact not_le_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) hn.2) h
  intro hx
  exact Real.sin_nonpos_of_nonnpos_of_neg_pi_le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx) hn.1.le

theorem Modes.half (j : Fin 4) (d : ℝ) :
    Modes (fun p => if component j p ≤ d then 1 else 0) := by
  refine Modes.limit 1 (fun n => (Modes.sine j (1/((n:ℝ)+1)) d).step
    (fun _ => ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)) (fun n p => ?_) (fun p => ?_)
  · split <;> simp
  apply tendsto_const_nhds.congr'
  filter_upwards [sine_sign (component j p-d)] with n hn
  simp only [hn,sub_nonpos]

theorem Modes.energy (e : ℝ) : Modes (energySymbol e) := by
  simpa only [energySymbol,component_zero] using Modes.half 0 e

#print axioms XuGap.SelectedSector.Modes.offset
#print axioms XuGap.SelectedSector.Modes.sine
#print axioms XuGap.SelectedSector.sine_sign
#print axioms XuGap.SelectedSector.Modes.half
#print axioms XuGap.SelectedSector.Modes.energy
end XuGap.SelectedSector
