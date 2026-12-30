import SectorFourth.Separated
import SectorFourth.PointTest

/-! Continuity of all fourteen point evaluations under independent motion of the vertices. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

theorem num_continuous (p a b : Bool) : Continuous (numerator p a b) := by
  unfold numerator
  split_ifs <;> fun_prop

theorem mass_continuous : Continuous mass2 := by unfold mass2; fun_prop

theorem free_continuous (n : ℕ) (a b : Double Leg) :
    ContinuousAt (fun y => free y a b) (centre n) := by
  by_cases h : (leg a).colour = (leg b).colour ∧ chir a ≠ chir b
  · simp only [free,if_pos h]
    have hd : Continuous (fun y : Frame => y (vertex a) - y (vertex b)) := by fun_prop
    exact (((num_continuous (chir a) (leg a).down (leg b).down).comp hd).continuousAt).div
      ((Complex.continuous_ofReal.comp (mass_continuous.comp hd)).pow 2).continuousAt
      (denominator n a b h.2)
  · simp only [free,if_neg h]; exact continuousAt_const

def euclidean (y : Frame) : Data := WickData samples (free y)

theorem euclidean_continuous (n : ℕ) : ContinuousAt euclidean (centre n) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro y hy
  have h := fun a b => (free_continuous n a b).tendsto.comp hy
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro j
    exact direct_limit (samples j) (fun a b => h (.inr a) (.inr b))
  · apply tendsto_pi_nhds.mpr
    intro j
    exact (Complex.continuous_re.tendsto _).comp (reflected_limit (samples j) h)

#print axioms SectorFourth.num_continuous
#print axioms SectorFourth.mass_continuous
#print axioms SectorFourth.free_continuous
#print axioms SectorFourth.euclidean
#print axioms SectorFourth.euclidean_continuous

end SectorFourth
end
