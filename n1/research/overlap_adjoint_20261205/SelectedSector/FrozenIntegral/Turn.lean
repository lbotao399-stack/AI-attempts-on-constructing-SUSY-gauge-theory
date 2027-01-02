import SeedIntegral.Actual

/-! Translate the outer derivative along the same physical link direction. No interchange of distinct generators is used. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → Config m → ℂ}

open HeldChart (link lie)
open NormedSpace
open scoped Matrix.Norms.Operator

theorem add_link (a b : ℝ) (v : Fin 3 → ℝ) :
    link ((a+b) • v) = link (a • v) * link (b • v) := by
  apply ActualSU2HaarU01.mat_injective
  change exp (lie ((a+b) • v)) = exp (lie (a • v)) * exp (lie (b • v))
  rw [add_smul,map_add,map_smul,map_smul]
  exact exp_add_of_commute (((Commute.refl (lie v)).smul_left a).smul_right b)

theorem turn_add (a b : ℝ) (v : Link m → Fin 3 → ℝ) (Z : Config m) :
    turn 1 v (a+b) Z = turn 1 v a (turn 1 v b Z) := by
  funext e
  simp only [turn,one_smul,add_link,mul_assoc]

theorem turn_origin (v : Link m → Fin 3 → ℝ) (Z : Config m) : turn 1 v 0 Z = Z := by
  funext e
  simp [turn,HeldChart.link_zero]

theorem turn_tendsto (v : Link m → Fin 3 → ℝ) (Z : Config m) :
    Tendsto (fun s => turn 1 v s Z) (𝓝 0) (𝓝 Z) := by
  have c : Continuous (fun s => turn 1 v s Z) := by
    apply continuous_pi
    intro e
    have d : Continuous (fun s : ℝ => (1:ℝ) • (s • v e)) := by fun_prop
    exact (HeldChart.continuous_link.comp d).mul continuous_const
  simpa only [turn_origin] using c.tendsto 0

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.add_link
#print axioms XuGap.FrozenIntegral.turn_add
#print axioms XuGap.FrozenIntegral.turn_origin
#print axioms XuGap.FrozenIntegral.turn_tendsto
