import SignedPressure.Horizon
import PressureWindow.Exceptional

/-! The real depth vanishes in measure on the central interval. No choice of subsequences in the coupling variable is involved. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory
namespace SignedPressure

open SlopeSelection PressureRatio
variable {w : Window} {Y : ℕ → ℕ → Sample w} {d K : ℕ} {a : Sample w} {n : ℕ} {W ε R : ℝ}

def SmallOn (I : Set ℝ) (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ I ∧ volume.real I - ε ≤ volume.real E ∧
      ∀ x ∈ E, f i N x ≤ ε

theorem depth_area (s : Fading Y d K) (small : Vanishes (Bad Y)) :
    SmallOn (Icc (w.l+w.c) (w.r-w.c)) (fun i N => (Y i N).u) := by
  intro δ p
  have m := w.expense
  let t := δ/(w.M+1)
  have h : 0 < t := by unfold t; positivity
  have v : t*(w.M+1) = δ := div_mul_cancel₀ _ (by positivity)
  have l : w.l ≤ w.l+w.c := le_add_of_nonneg_right w.width.le
  have u : w.r-w.c ≤ w.r := sub_le_self _ w.width.le
  have r : w.l+w.c ≤ w.r-w.c := by linarith [w.width,w.space]
  let I := Icc (w.l+w.c) (w.r-w.c)
  filter_upwards [inside s small (one_div_pos.mpr h).le p] with i y
  filter_upwards [y] with N z
  let G := (Y i N).G
  have k := (Y i N).cert.budget
  have c : ContinuousOn G I := k.cont.mono (Icc_subset_Icc l u)
  let E := {x | x ∈ I ∧ G x ≤ 1/t}
  have meas : MeasurableSet E := (isClosed_Icc.isClosed_le c continuousOn_const).measurableSet
  have sub : E ⊆ I := fun _ b => b.1
  have j : (∫ x in I, G x) ≤ w.M := by
    have a := k.bound _ _ l r u _ (stretch_id w.small l u)
    rw [intervalIntegral.integral_of_le r] at a
    rw [show I = Icc (w.l+w.c) (w.r-w.c) from rfl,integral_Icc_eq_integral_Ioc]
    exact a
  have nn : ∀ x ∈ I, 0 ≤ G x := fun x hx => k.pos x (Icc_subset_Icc l u hx)
  have j' : (∫ x in I, max (G x) 0) ≤ w.M := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc ?_)) j
    intro x hx
    exact max_eq_left (nn x hx)
  haveI : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
  refine ⟨E,meas,sub,?_,fun x hx => z x ⟨l.trans hx.1.1,hx.1.2⟩ hx.2⟩
  refine le_trans (sub_le_sub_left (show t*w.M ≤ δ by linarith) _)
    (PressureWindow.price_bad (I := I) measurableSet_Icc meas sub
    (by apply ContinuousOn.integrableOn_Icc; intro x hx; exact (c x hx).max continuousWithinAt_const) j' h (fun _ => le_max_right _ _) ?_)
  intro x hx out
  exact le_trans (le_of_not_ge fun b => out ⟨hx,b⟩) (le_max_left _ _)

end SignedPressure

#print axioms SignedPressure.depth_area
