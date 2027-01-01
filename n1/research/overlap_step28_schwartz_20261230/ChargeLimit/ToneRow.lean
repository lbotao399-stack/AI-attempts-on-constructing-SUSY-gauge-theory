import ChargeLimit.ToneCos

/-! A bound for every subtracted row in terms of the absolute second moment. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}
open Screening (cosSite sinSite wilsonCost)
variable {u W : ℝ}

def Moment (c : SU2 → ℝ) (W : ℝ) :=
  ∀ {N : ℕ+} (i : Fin 4) (x : Lattice N),
    ∑ y, (sep i x y:ℝ)^2 * |kernel c (strand N i x) (strand N i y)| ≤ W

theorem moment (hc : IsCutoff c) : ∃ W : ℝ, 0 < W ∧ Moment c W := by
  obtain ⟨W,hw,h⟩ := LocalResponse.weighted hc 2
  exact ⟨W,hw,fun i x => h (strand _ i x) (strand _ i)⟩

lemma row (h : Moment c W) (cut x : Lattice N) (i j : Fin 4) :
    |∑ y, (corr cut j x y - corr cut i x y) * kernel c (strand N i x) (strand N i y)| ≤
      (mesh N/2)^2 / 2 * W := by
  have ht := mul_le_mul_of_nonneg_left (h i x)
    (show 0 ≤ (mesh N/2)^2 / 2 by positivity)
  rw [Finset.mul_sum] at ht
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
  intro y _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (cancellation cut x y i j) (abs_nonneg _)).trans_eq
    (by ring)

lemma count (N : ℕ+) (W : ℝ) :
    ∑ _x : Lattice N, (mesh N/2)^2 / 2 * W =
      (Real.pi^2/2 * W) * (N.val:ℝ)^2 := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  rw [Finset.sum_const,Finset.card_univ,TreeHaar.card_sites,nsmul_eq_mul,Nat.cast_pow,mesh]
  field_simp

end ChargeLimit.GaugeWave
