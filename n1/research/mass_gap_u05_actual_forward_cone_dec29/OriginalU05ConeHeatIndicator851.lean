import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecificLimits.Basic
open Filter Topology Set Polynomial
namespace XuGap.NativeSchwartz
noncomputable section
def originalU05HeatRamp851 (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1-((n:ℝ)+1)*max 0 (max (a-x) (x-b)))
theorem originalU05HeatRampBound851 (a b : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ originalU05HeatRamp851 a b n x ∧ originalU05HeatRamp851 a b n x ≤ 1 := by
  unfold originalU05HeatRamp851
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  exact sub_le_self _ (mul_nonneg (by positivity) (le_max_left _ _))
theorem originalU05HeatRampLimit851 (a b x : ℝ) :
    Tendsto (fun n => originalU05HeatRamp851 a b n x) atTop
      (𝓝 (if x ∈ Icc a b then (1:ℝ) else 0)) := by
  classical
  by_cases hx : x ∈ Icc a b
  · have hmax : max (a-x) (x-b) ≤ 0 := max_le (by linarith [hx.1]) (by linarith [hx.2])
    simp [hx,originalU05HeatRamp851,max_eq_left hmax]
  · rw [if_neg hx]
    let m := max 0 (max (a-x) (x-b))
    have hm : 0 < m := by
      by_cases ha : a ≤ x
      · have hb : b < x := lt_of_not_ge (fun hb => hx ⟨ha,hb⟩)
        exact (sub_pos.mpr hb).trans_le ((le_max_right _ _).trans (le_max_right _ _))
      · have ha' : x < a := lt_of_not_ge ha
        exact (sub_pos.mpr ha').trans_le ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨N,hN⟩ := exists_nat_gt (1/m)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnm : 1 ≤ ((n:ℝ)+1)*m := by
      have h' := (div_lt_iff₀ hm).1 hN
      have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hm.le]
    unfold originalU05HeatRamp851
    change 0 = max 0 (1-((n:ℝ)+1)*m)
    rw [max_eq_left (by linarith)]
theorem originalU05HeatIndicatorPolynomial851 (a b : ℝ) :
    ∃ P : ℕ → ℝ[X],
      (∀ n x, x ∈ Icc (0:ℝ) 1 → |(P n).eval x| ≤ 2) ∧
      ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => (P n).eval x) atTop
        (𝓝 (if x ∈ Icc a b then (1:ℝ) else 0)) := by
  classical
  have ha (n : ℕ) : ∃ P : ℝ[X], ∀ x ∈ Icc (0:ℝ) 1,
      |P.eval x-originalU05HeatRamp851 a b n x| < 1/((n:ℝ)+1) := by
    apply exists_polynomial_near_of_continuousOn
    · unfold originalU05HeatRamp851
      fun_prop
    · positivity
  choose P hP using ha
  refine ⟨P,?_,?_⟩
  · intro n x hx
    have hh := hP n x hx
    have hr := originalU05HeatRampBound851 a b n x
    have hrec : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      |(P n).eval x| = |(P n).eval x-originalU05HeatRamp851 a b n x+originalU05HeatRamp851 a b n x| := by ring_nf
      _ ≤ |(P n).eval x-originalU05HeatRamp851 a b n x|+|originalU05HeatRamp851 a b n x| := abs_add_le ..
      _ ≤ 2 := by rw [abs_of_nonneg hr.1];linarith [hr.2]
  · intro x hx
    have hsmall : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def,Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    have hd : Tendsto (fun n => (P n).eval x-originalU05HeatRamp851 a b n x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using (hP n x hx).le) hsmall
    have hr := originalU05HeatRampLimit851 a b x
    simpa using hd.add hr
#print axioms originalU05HeatRampBound851
#print axioms originalU05HeatRampLimit851
#print axioms originalU05HeatIndicatorPolynomial851
end
end XuGap.NativeSchwartz
