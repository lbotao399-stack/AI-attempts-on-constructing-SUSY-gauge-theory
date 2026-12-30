import Recovered.Positive
import BareLinks

/-! Explicit everywhere-positive auxiliary bond at any measurable link blocking map. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure)
variable {n m : ℕ} {A V : Config n}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
open scoped Matrix.L2OpNorm
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one)
variable {α : ℝ} {F : Config m → Config n}
def penalty (α : ℝ) (W V : Config n) :=
  α * ∑ i, ‖fundamental (V i) - fundamental (W i)‖^2

theorem penalty_bound (h : 0 ≤ α) (W V : Config n) :
    penalty α W V ≤ 16*α*(n:ℝ)^4 := by
  have b (i : Link n) : ‖fundamental (V i) - fundamental (W i)‖^2 ≤ (4:ℝ) := by
    have u := norm_sub_le (fundamental (V i)) (fundamental (W i))
    rw [fund_norm_one,fund_norm_one] at u
    exact (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => b i)) h)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Link,Site,Fintype.card_prod,
    Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

def chordSquare (p : SU2 × SU2) := ‖fundamental p.1 - fundamental p.2‖^2

theorem chordBorel : Measurable chordSquare :=
  (((continuous_link.comp continuous_fst).sub (continuous_link.comp continuous_snd)).norm.pow
    2).measurable

theorem penalty_component (a : Measurable F) (i : Link n) :
    Measurable fun x : Config m × Config n => chordSquare (x.2 i,F x.1 i) := by
  have f : Measurable (fun x : Config m × Config n => x.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have g : Measurable (fun x : Config m × Config n => F x.1 i) :=
    (measurable_pi_apply i).comp (a.comp measurable_fst)
  exact chordBorel.comp (f.prodMk g)

theorem penalty_meas (a : Measurable F) :
    Measurable (Function.uncurry (fun U V => penalty α (F U) V)) := by
  change Measurable (fun x : Config m × Config n =>
    α * ∑ i : Link n, chordSquare (x.2 i,F x.1 i))
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => penalty_component a i))

def smooth (h : 0 ≤ α) (a : Measurable F) : Tilt m n where
  cost U := penalty α (F U)
  borel := penalty_meas a
  pos _ _ := mul_nonneg h (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  finite U := ⟨_,penalty_bound h (F U)⟩

theorem smooth_floor (h : 0 ≤ α) (a : Measurable F) (G : Set (Config n)) :
    lowerOn (smooth h a).bond G (Real.exp (-(16*α*(n:ℝ)^4))) :=
  Tilt.local_price _ (fun U V _ => penalty_bound h (F U) V)

#print axioms XuGap.MagneticGrid.Recovered.penalty
#print axioms XuGap.MagneticGrid.Recovered.penalty_bound
#print axioms XuGap.MagneticGrid.Recovered.chordSquare
#print axioms XuGap.MagneticGrid.Recovered.chordBorel
#print axioms XuGap.MagneticGrid.Recovered.penalty_component
#print axioms XuGap.MagneticGrid.Recovered.penalty_meas
#print axioms XuGap.MagneticGrid.Recovered.smooth
#print axioms XuGap.MagneticGrid.Recovered.smooth_floor

end XuGap.MagneticGrid.Recovered
end
