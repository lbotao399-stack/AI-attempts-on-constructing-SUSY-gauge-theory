import SelectedSector.FaceFunctional
import SelectedSector.ExitSum

/-! Only the tangential links change at the exit. Integrate over
the two independent sets of internal links with their original measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01
variable {ι : Type} [Fintype ι] {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (β : ℝ) {A D : Y → ι → SU2}

omit [BorelSpace Y] [SecondCountableTopology Y] [CompactSpace Y] [TopologicalSpace Y] in
theorem cut_integrable (ha : Measurable A) (hd : Measurable D) :
    Integrable (fun p : Y × Y => (cutWeight β (A p.1,D p.2) : ℂ)) (μ.prod μ) := by
  simpa only [mul_one] using face_integrable
    (integrable_const (μ:= μ.prod μ) (1:ℂ))
    ((ha.comp measurable_fst).prodMk (hd.comp measurable_snd)) (cutWeight β)

def cutFunctional (ha : Measurable A) (hd : Measurable D) : C(Y × Y, ℂ) →L[ℝ] ℂ :=
  faceFunctional (cut_integrable μ β ha hd)

theorem cut_factor (ha : Measurable A) (hd : Measurable D)
    {F : C(Y × Y, ℂ)} {h : Y → ℂ}
    (factor : ∀ x y, F (x,y) = conj (h x) * h y) :
    cutFunctional μ β ha hd F = facePairing μ h A D (cutWeight β) := by
  apply integral_congr_ae
  filter_upwards with p
  change F (p.1,p.2) * _ = _
  rw [factor,mul_comm]

omit [BorelSpace Y] [SecondCountableTopology Y] [CompactSpace Y] [TopologicalSpace Y]
    [Fintype ι] in
theorem turn_measurable (ha : Measurable A) (g : ι → SU2) : Measurable (turn g A) :=
  measurable_pi_lambda _ fun i =>
    (measurable_const.mul ((measurable_pi_apply i).comp ha)).mul measurable_const

theorem cut_factor_bound (hb : 0 ≤ β) (ha : Measurable A) (g : ι → SU2)
    {F : C(Y × Y, ℂ)} {h : Y → ℂ} (hi : Integrable h μ)
    (factor : ∀ x y, F (x,y) = conj (h x) * h y) :
    ‖cutFunctional μ β ha (turn_measurable ha g) F‖ ≤ (cutFunctional μ β ha ha F).re := by
  rw [cut_factor μ β _ _ factor,cut_factor μ β _ _ factor]
  exact face_turn hb hi ha g

#print axioms XuGap.SelectedSector.cut_integrable
#print axioms XuGap.SelectedSector.cutFunctional
#print axioms XuGap.SelectedSector.cut_factor
#print axioms XuGap.SelectedSector.turn_measurable
#print axioms XuGap.SelectedSector.cut_factor_bound
end XuGap.SelectedSector
