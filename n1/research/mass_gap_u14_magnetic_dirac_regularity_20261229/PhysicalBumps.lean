import Regularity.ChartData

/-!
# Actual separated test pairs with a fixed positive normalization
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

def physicalMass (f g : Vec → ℝ) := (∫ x, f x) * ∫ x, g x

theorem Physical.mass_pos (h : Physical f g) : 0 < physicalMass f g := by
  obtain ⟨a,p⟩ := h.f₀
  obtain ⟨b,q⟩ := h.g₀
  exact mul_pos
    (integral_pos_of_integrable_nonneg_nonzero h.left.continuous
      (h.left.continuous.integrable_of_hasCompactSupport h.first) h.fpos p.ne')
    (integral_pos_of_integrable_nonneg_nonzero h.right.continuous
      (h.right.continuous.integrable_of_hasCompactSupport h.second) h.gpos q.ne')

theorem physical_bumps (h : 1/2 < dist a b) : Physical (bump a) (bump b) := by
  refine ⟨(bump a).contDiff,(bump b).contDiff,(bump a).hasCompactSupport,
    (bump b).hasCompactSupport,fun _ => (bump a).nonneg,fun _ => (bump b).nonneg,
    ⟨a,?_⟩,⟨b,?_⟩,?_⟩
  · rw [(bump a).one_of_mem_closedBall (Metric.mem_closedBall.mpr
      (by rw [dist_self];norm_num [bump]))]
    exact zero_lt_one
  · rw [(bump b).one_of_mem_closedBall (Metric.mem_closedBall.mpr
      (by rw [dist_self];norm_num [bump]))]
    exact zero_lt_one
  rw [(bump a).tsupport_eq,(bump b).tsupport_eq]
  refine Set.disjoint_left.mpr ?_
  intro x ha hb
  have a₀ : dist x a ≤ 1/4 := Metric.mem_closedBall.mp ha
  have b₀ : dist x b ≤ 1/4 := Metric.mem_closedBall.mp hb
  linarith [dist_triangle a x b,dist_comm x a]

theorem example_pair : Physical (bump 0) (bump 1) :=
  physical_bumps (by rw [dist_zero_left,norm_one];norm_num)

theorem physical_cancel (h : Charts d f g) (p : Physical f g) :
    (d^8 * (∫ y, periodize d f y ∂unitMeasure) * (∫ y, periodize d g y ∂unitMeasure)) /
      physicalMass f g = 1 := by
  rw [h.volume_eq]
  exact div_self p.mass_pos.ne'

#print axioms XuGap.MagneticGrid.Regularity.physicalMass
#print axioms XuGap.MagneticGrid.Regularity.Physical.mass_pos
#print axioms XuGap.MagneticGrid.Regularity.physical_bumps
#print axioms XuGap.MagneticGrid.Regularity.example_pair
#print axioms XuGap.MagneticGrid.Regularity.physical_cancel

end XuGap.MagneticGrid.Regularity
