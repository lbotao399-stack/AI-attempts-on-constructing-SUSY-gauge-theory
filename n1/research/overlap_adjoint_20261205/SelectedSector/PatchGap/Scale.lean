import PatchGap.Quantitative
import PatchGap.ReadGauge

/-! One neighborhood and one family of constants serve all periods, placements, route assignments and physical marks with this fixed bond template and length ceiling. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]
variable {T I : Type} [Fintype T] [Fintype I]
variable (b : Bond S T I)

structure Bond.Estimate (b : Bond S T I) (N : ℕ) where
  radius : ℝ
  pos : 0 < radius
  c : Fin 3 → ℝ
  nn : ∀ i, 0 ≤ c i
  neighborhood : ∀ x, ‖x‖ < radius → ∀ᶠ y in 𝓝 x, b.good y
  bound : ∀ (x d v : Input S T I) (δ : ℝ), ‖x‖ < radius →
    Size (unitCost^N) (price N*δ) x d v → ∀ i, |b.read x d i - b.read 0 v i| ≤ c i*δ

theorem Bond.estimate_exists (N : ℕ) : Nonempty (b.Estimate N) := by
  obtain ⟨D,hd,stable⟩ := b.stable
  have a : ∀ᶠ x in 𝓝 (0 : Input S T I), b.good x := b.protected
  obtain ⟨r,hr,cap⟩ := Metric.eventually_nhds_iff.mp (a.eventually_nhds.and stable)
  simp only [dist_zero_right] at cap
  refine ⟨⟨r,hr,fun i => D i*(price N*unitCost^N+price N),
    fun i => mul_nonneg (hd i) (add_nonneg (mul_nonneg (price_nn N) (unit_pos N).le)
      (price_nn N)), fun x hx => (cap hx).1,?_⟩⟩
  intro x d v δ hx size i
  refine ((cap hx).2 i d v).trans ?_
  have nn := (norm_nonneg _).trans size.base
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul size.base size.speed (norm_nonneg _) nn) size.error) (hd i)).trans_eq ?_
  ring

def Bond.estimate (N : ℕ) := (b.estimate_exists N).some

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Bond.Estimate
#print axioms XuGap.PatchGap.Bond.estimate_exists
#print axioms XuGap.PatchGap.Bond.estimate
