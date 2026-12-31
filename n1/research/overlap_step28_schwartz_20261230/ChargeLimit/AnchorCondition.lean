import ChargeLimit.AnchorSize
import ChargeLimit.AnchorOrders
import ChargeLimit.AnchorSigned

/-! Eliminate the Hilbert realization from the condition number. The certified radius, normalization factor and error budget are scalar functions of the same low-order readings. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

lemma condition_eq (hs : p.Signal (vacuumNumber (kinBase W)))
    (hu : p.Solves (vacuumNumber (kinBase W)) u) :
    p.condition (vacuumNumber (kinBase W)) = (p.frame (kinBase W)).bound u := by
  rw [condition,p.size_eq W hs hu,p.root_div W,p.root_change W,p.root_change W,
    p.root_energy _ hu,p.tail_eq]
  simp [Frame.bound,Frame.first,Frame.second,Frame.third,Frame.div,Frame.changeAt,Frame.act]

theorem numerical (hl : LocalMoments m) (hs : p.Signal m) (hu : p.Solves m u) :
    p.Bound m u (p.condition m) ∧ p.size m = ‖u‖ ∧ p.responseSize m = ‖u 2‖ := by
  obtain ⟨T,W,_,hm⟩ := model hl
  rw [← hm] at hs hu ⊢
  rw [p.condition_eq W hs hu]
  exact ⟨p.frame_bound W hs hu,p.size_eq W hs hu,p.response_eq W hs hu⟩

theorem numbers_short (h : Short m m') :
    p.condition m = p.condition m' ∧ p.size m = p.size m' ∧ p.responseSize m = p.responseSize m' := by
  simp only [condition,size,responseSize,strength,amplitude,root,basis,p.slope_short h,p.probes h,
    and_self]

theorem clipped_numbers (hl : LocalMoments m) (hs : p.Signal (Screen.clip m))
    (hu : p.Solves (Screen.clip m) u) :
    p.Bound (Screen.clip m) u (p.condition (Screen.clip m)) ∧
      p.size (Screen.clip m) = ‖u‖ ∧ p.responseSize (Screen.clip m) = ‖u 2‖ := by
  have he := Screen.clip_eq m
  have ha : Short (Screen.clip m) m := by
    intro b h₁ h₂
    exact he b (by unfold Screen.allows; omega)
  obtain ⟨hc,hx,hw⟩ := p.numbers_short ha
  rw [hc,hx,hw]
  simpa only [Bound,atFit,read_congr he] using
    p.numerical hl ((p.signal_congr he).mp hs) ((p.solves_congr he).mp hu)

def budget (m : Word → ℂ) (δ ε : ℝ) := 2 * p.condition m * (ε + δ * (1 + 6 * p.size m))

theorem certified {δ ε : ℝ} (hl : LocalMoments m) (hs : p.Signal (Screen.clip m))
    (hu : p.Solves (Screen.clip m) u) (hg : p.Accuracy (Screen.clip m) m' δ)
    (hd : 0 ≤ δ) (hc : 12 * p.condition (Screen.clip m) * δ ≤ 1) (he : 0 ≤ ε)
    (hh : p.budget (Screen.clip m) δ ε < p.responseSize (Screen.clip m))
    (hx : ∀ i, ‖atFit m' (p.probe i) x‖ ≤ ε^2) :
    x 2 ≠ 0 ∧ ‖Ordered.normalize x - Ordered.normalize u‖ ≤
      (1 + 2 * p.size (Screen.clip m) / p.responseSize (Screen.clip m)) *
        p.budget (Screen.clip m) δ ε := by
  obtain ⟨ha,hs',hr⟩ := p.clipped_numbers hl hs hu
  rw [budget,hs',hr] at hh ⊢
  have hw : u 2 ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num) ha.1.le) (by positivity)) hh)
  exact p.calibrated_error hw ha hg hd hc he hh hx

end Port

end ChargeLimit.Stability
