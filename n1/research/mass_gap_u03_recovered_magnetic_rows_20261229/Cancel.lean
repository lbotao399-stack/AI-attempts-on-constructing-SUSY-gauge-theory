import Recovered.Compacts

/-! Cancel the unknown common grid reading before taking either limit. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}
open XuGap.MagneticFock947
open Finset
variable (A B : PositivePair)


def anchor (L : Micro S) (m : ℕ) (y : MagCoord × MagCoord) :=
  centerRead L m y / cellVolume S (m+3)^2

theorem expand (L : Micro S) (m : ℕ) (y : MagCoord × MagCoord)
    (u v : FlatSite (m+3) → ℝ) :
    testPair L (interpolate u) (interpolate v) -
      (profileMass S (interpolate u) * profileMass S (interpolate v)) * anchor L m y =
    ∑ x, ∑ z, u x * v z * (centerRead L m (meshPoint x,meshPoint z) - centerRead L m y) := by
  have e : 2 < m+3 := by omega
  have a : 0 < cellVolume S (m+3) := by
    have := S.period_pos
    unfold cellVolume
    positivity
  rw [test_weighted,interpolate_mass e,interpolate_mass e]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold anchor centerRead
  field_simp
  ring

theorem PositivePair.increment (h : translations z₀ D) (hy : y ∈ offPeriods) :
    ∀ᶠ m in atTop, ∀ b : Bool, Tendsto
      (fun t => A.cut b m (z₀.stage t) - A.volume S b m * anchor (z₀.stage t) m y)
      D (𝓝 0) := by
  filter_upwards [A.centered h hy] with m r
  intro b
  unfold PositivePair.cut PositivePair.volume sampledTest sampledMass Sampler.read
  simp_rw [expand]
  have i (x z : FlatSite (m+3)) : Tendsto
      (fun t => A.first.coeff b x * A.last.coeff b z *
        (centerRead (z₀.stage t) m (meshPoint x,meshPoint z) - centerRead (z₀.stage t) m y))
      D (𝓝 0) := by
    by_cases p : A.first.coeff b x = 0
    · simp only [p,zero_mul]; exact tendsto_const_nhds
    by_cases q : A.last.coeff b z = 0
    · simp only [q,mul_zero,zero_mul]; exact tendsto_const_nhds
    have j : aligned z₀ D m (meshPoint x,meshPoint z) y := r b x z p q
    unfold aligned at j
    simpa only [mul_zero] using j.const_mul (A.first.coeff b x * A.last.coeff b z)
  simpa only [sum_const_zero] using tendsto_finset_sum univ
    (fun x _ => tendsto_finset_sum univ (fun z _ => i x z))

#print axioms XuGap.MagneticGrid.Recovered.anchor
#print axioms XuGap.MagneticGrid.Recovered.expand
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.increment

end XuGap.MagneticGrid.Recovered
end
