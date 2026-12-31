import ChargeLimit.AnomalyODE
import ChargeLimit.AnomalyScaleODE
import ChargeLimit.PowerLimit

/-! Exact simultaneous dilation on all pairs, for every positive
scale. There is no normalization factor in either test. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered
variable (W : IsWightman R)

def sixth (f g : Test) :=
  (E (corr W) (mirror f) g + 8 * corr W (mirror f) g) / 2

def eighth (f g : Test) :=
  (-E (corr W) (mirror f) g - 6 * corr W (mirror f) g) / 2

lemma split_connected (f g : Test) :
    connected (vacuumNumber (kin W)) f g = sixth W f g + eighth W f g := by
  rw [connected_inner W,← corr_apply,sixth,eighth]
  ring

theorem powers (A : Supersymmetry R) (h : conserved R 0 1)
    (f g : Test) {s : ℝ} (hs : 0 < s) :
    connected (vacuumNumber (kin W)) (dilate s f) (dilate s g) =
      (s:ℂ)^6 * sixth W f g + (s:ℂ)^8 * eighth W f g := by
  have he := solve (first W (mirror f) g) (second_conserved W A h (mirror f) g) hs
  rw [evaluate_zero,evaluate_zero,evaluate,rescale,rescale,neg_neg,Real.exp_log hs,
    dilate_mirror hs] at he
  rw [connected_inner W,← corr_apply]
  exact he

end ChargeLimit.Anomaly
