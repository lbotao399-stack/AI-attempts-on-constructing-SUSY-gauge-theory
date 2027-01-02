import SelectedSector.Modes

/-! A closed half-line from uniformly bounded polynomial approximants.
The value at the atom of the threshold is retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


def ramp (n : ℕ) (x : ℝ) := max 0 (1 - (n:ℝ) * max x 0)

theorem ramp_mem (n : ℕ) (x : ℝ) : ramp n x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n)
    (le_max_right _ _)))⟩

theorem ramp_limit (x : ℝ) : Tendsto (fun n => ramp n x) atTop (𝓝 (if x ≤ 0 then 1 else 0)) := by
  by_cases hx : x ≤ 0
  · simp [ramp,hx,max_eq_right hx,tendsto_const_nhds]
  rw [if_neg hx]
  have hp := lt_of_not_ge hx
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/x))] with n hn
  exact (max_eq_left (sub_nonpos.mpr (by rw [max_eq_left hp.le]; exact (div_le_iff₀ hp).mp hn))).symm

theorem step_approx :
    ∃ P : ℕ → Polynomial ℝ, (∀ n, ∀ x ∈ Icc (-1:ℝ) 1, |(P n).eval x| ≤ 2) ∧
      ∀ x ∈ Icc (-1:ℝ) 1, Tendsto (fun n => (P n).eval x) atTop
        (𝓝 (if x ≤ 0 then 1 else 0)) := by
  have ha (n : ℕ) := exists_polynomial_near_of_continuousOn (-1) 1 (ramp n)
    (by unfold ramp; fun_prop) (1/((n:ℝ)+1)) (by positivity)
  choose P h using ha
  refine ⟨P,?_,fun x hx => ?_⟩
  · intro n x hx
    have hb := h n x hx
    have he : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    have hr := ramp_mem n x
    rw [abs_lt] at hb
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2]
  have ht : Tendsto (fun n => (P n).eval x - ramp n x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n x hx).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_add_cancel,zero_add] using ht.add (ramp_limit x)

theorem Modes.step {q : FourMomentum → ℝ} (h : Modes (fun p => (q p:ℂ)))
    (hb : ∀ p, q p ∈ Icc (-1:ℝ) 1) :
    Modes (fun p => if q p ≤ 0 then 1 else 0) := by
  obtain ⟨P,hP,hL⟩ := step_approx
  refine Modes.limit 2 (fun n => h.poly (P n)) (fun n p => ?_) (fun p => ?_)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact hP n _ (hb p)
  by_cases hp : q p ≤ 0 <;> simpa [hp] using (hL _ (hb p)).ofReal

#print axioms XuGap.SelectedSector.ramp
#print axioms XuGap.SelectedSector.ramp_mem
#print axioms XuGap.SelectedSector.ramp_limit
#print axioms XuGap.SelectedSector.step_approx
#print axioms XuGap.SelectedSector.Modes.step
end XuGap.SelectedSector
