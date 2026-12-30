import XuGap.WardImbalanceScale

/-!
# A constant tolerance in the modulus-eight observation
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem signal_floor (hd : bias r m ≤ 1/2) : Real.exp (-3) ≤ signal r m ^ 2 := by
  have hb : (4:ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  rw [Real.exp_neg]
  rw [← one_div]
  apply le_trans (one_div_le_one_div_of_le (show (0:ℝ) < 4 by norm_num) hb)
  unfold bias at hd
  nlinarith

variable (hm : 0 < m)
include hm

theorem constant_tolerance {M A B u E D : ℝ} (hu : 0 ≤ u)
    (hr : realBounds r m A B u E) (hc : phaseBound r M A B D)
    (hd : bias r M ≤ 1/2) (he : 0 ≤ E) (hD : 0 ≤ D)
    (hs : u*(3+2*D)+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 16*(u*(3+2*D)+4*E) :=
  two_mass r m hm hu hr hc (signal_floor r M hd) (by positivity) hs

theorem probe_event {M A B u E D : ℝ} (hM : 0 < M) (hu : 0 ≤ u)
    (hr : realBounds r m A B u E) (hc : phaseBound r M A B D)
    (hp : event r M ≤ 1/4) (he : 0 ≤ E) (hD : 0 ≤ D)
    (hs : u*(3+2*D)+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 16*(u*(3+2*D)+4*E) :=
  constant_tolerance r m hm hu hr hc (by linarith only [bias_le_event r M hM,hp]) he hD hs

#print axioms XuGap.WardImbalance.signal_floor
#print axioms XuGap.WardImbalance.constant_tolerance
#print axioms XuGap.WardImbalance.probe_event

end XuGap.WardImbalance
