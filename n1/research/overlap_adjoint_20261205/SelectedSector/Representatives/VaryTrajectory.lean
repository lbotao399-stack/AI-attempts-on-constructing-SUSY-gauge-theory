import LatticeGap.Final

/-! An interval of larger bare couplings at bounded distance leaves the
prescribed positive or zero masses and every residual power unchanged. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap

variable (tr : Trajectory)

theorem inverse_log_limit :
    Tendsto (fun N => Real.log (1/tr.a N)) atTop atTop := by
  have hs : Tendsto tr.a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tr.a_lim,Eventually.of_forall tr.a_pos⟩
  simpa only [one_div,Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hs)

theorem varied_run (β : ℕ → ℕ → ℝ) {C : ℝ}
    (hb : ∀ i N, tr.β i N ≤ β i N ∧ β i N ≤ tr.β i N + C) (i : ℕ) :
    Tendsto (fun N => β i N / Real.log (1/tr.a N)) atTop (𝓝 (3/Real.pi^2)) := by
  have h := (tr.β_run i).add ((tendsto_const_nhds (x := C)).div_atTop (inverse_log_limit tr))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tr.β_run i) h ?_ ?_
  · filter_upwards [(inverse_log_limit tr).eventually_ge_atTop 0] with N hN
    exact div_le_div_of_nonneg_right (hb i N).1 hN
  · filter_upwards [(inverse_log_limit tr).eventually_ge_atTop 0] with N hN
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hb i N).2 hN

theorem varied_mass (β : ℕ → ℕ → ℝ) {C : ℝ}
    (hb : ∀ i N, tr.β i N ≤ β i N ∧ β i N ≤ tr.β i N + C) (i k : ℕ) :
    Tendsto (fun N => tr.m i N / tr.a N * β i N^k) atTop (𝓝 0) := by
  have h₀ : 0 < (3/Real.pi^2:ℝ) := by positivity
  have h := (varied_run tr β hb i).div (tr.β_run i) h₀.ne'
  rw [div_self h₀.ne'] at h
  have he := (tr.m_lim i k).mul (h.pow k)
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [(tr.β_run i).eventually (lt_mem_nhds h₀),
    (inverse_log_limit tr).eventually (eventually_gt_atTop 0)] with N hN hL
  have hl : Real.log (1/tr.a N) ≠ 0 := hL.ne'
  have hn : tr.β i N ≠ 0 := fun hz => by
    change 0 < tr.β i N / Real.log (1/tr.a N) at hN
    rw [hz,zero_div] at hN
    exact lt_irrefl _ hN
  simp only [Pi.div_apply,div_div_div_cancel_right₀ hl,div_pow]
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hn)]

def variedTrajectory (β : ℕ → ℕ → ℝ) {C : ℝ}
    (hb : ∀ i N, tr.β i N ≤ β i N ∧ β i N ≤ tr.β i N + C) : Trajectory :=
  { tr with
    β := β
    β_nonneg := fun i N => (tr.β_nonneg i N).trans (hb i N).1
    β_run := varied_run tr β hb
    m_lim := varied_mass tr β hb }

#print axioms XuGap.SelectedSector.inverse_log_limit
#print axioms XuGap.SelectedSector.varied_run
#print axioms XuGap.SelectedSector.varied_mass
#print axioms XuGap.SelectedSector.variedTrajectory
end XuGap.SelectedSector
