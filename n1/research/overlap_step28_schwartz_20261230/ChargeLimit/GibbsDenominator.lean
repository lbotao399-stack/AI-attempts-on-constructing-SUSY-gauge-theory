import ChargeLimit.GibbsFrame

/-! A lower bound on the full conditional partition with the exact product of one-link cap masses. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {a A b : ℝ} {hc : IsCutoff c}

lemma dist_cap (hr : 0 < r) (hf : F ∈ Laplace.cap G r) :
    distSq F G ≤ (Fintype.card (Free N) : ℝ) * r^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((Laplace.mem_cap hr).mp hf i).le 2)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at h
  exact h

abbrev m (N : ℕ+) := Fintype.card (Free N)

lemma Pinned.inside (h : Pinned β hc V a A b G) (hA : 0 ≤ A) (hb : 0 < β)
    (hr : 0 < r) (hR : r ≤ b) (hs : β*r^2 = 1) (hf : F ∈ Laplace.cap G r) :
    peak β hc V * Real.exp (-A * (m N:ℝ)) ≤ weight β c V F := by
  have hh : F ∈ Laplace.cap G b := ball_subset_ball hR (show Laplace.point F ∈ ball _ r from hf)
  apply le_trans _ (h.low F hh)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h.pos.le
  calc
    _ = -(A*β) * ((m N:ℝ) * r^2) := by linear_combination A * (m N:ℝ) * hs
    _ ≤ _ := mul_le_mul_of_nonpos_left (dist_cap hr hf) (neg_nonpos.mpr (mul_nonneg hA hb.le))

theorem Pinned.lower (h : Pinned β hc V a A b G) (hA : 0 ≤ A) (hb : 0 < β)
    (hr : 0 < r) (hR : r ≤ b) (hs : β*r^2 = 1) :
    peak β hc V * Real.exp (-A * (m N:ℝ)) * mass r ^ m N ≤ TreeHaar.density β c V := by
  let S := Laplace.cap G r
  have hm := Laplace.cap_measurable G r
  let d := peak β hc V * Real.exp (-A * (m N:ℝ))
  have hi : Integrable (S.indicator (fun _ => d)) (law (Free N)) :=
    (integrable_const _).indicator hm
  have he (F : Links (Free N)) : S.indicator (fun _ => d) F ≤ weight β c V F := by
    by_cases hh : F ∈ S
    · rw [indicator_of_mem hh]
      exact h.inside hA hb hr hR hs hh
    rw [indicator_of_notMem hh]
    exact weight_nonneg hc β V F
  have hu := integral_mono hi (TreeHaar.integrable β hc V) he
  rw [integral_indicator_const _ hm,smul_eq_mul,cap_mass G hr,mul_comm] at hu
  exact hu

end ChargeLimit.Gibbs
