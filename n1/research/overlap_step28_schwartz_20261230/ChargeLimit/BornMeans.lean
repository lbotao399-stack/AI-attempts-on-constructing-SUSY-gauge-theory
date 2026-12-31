import ChargeLimit.BornMeasured

/-! Readings with one common triple can be pooled without choosing
or integrating any operators across sectors. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → QuantumTheory}

lemma mean_energy (ha : Moment.Represents P U 3 M) (hc : ∀ s, Valid (U s) z y w)
    (α : Fin 2) (hf : HasCompactSupport (⇑f)) :
    M (derivativeWord α hf) = (‖w‖:ℂ)^2 * M (normWord α hf) := by
  have hg := words_mono (by decide : 2 ≤ 3) (ho_le _ (derivative_length α hf))
  have hn := words_mono (by decide : 2 ≤ 3) (ho_le _ (norm_length α hf))
  rw [ha.average hg,ha.average hn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  obtain ⟨a,_,_,hw⟩ := (hc s).1.2
  rw [derivative_value (base (hc s).1.1) a,hw]

lemma mean_action (ha : Moment.Represents P U 3 M) (hc : ∀ s, Valid (U s) z y w)
    (α : Fin 2) (hf : f ∈ supported n) :
    M (actionWord z y α n (supported.compact hf)) =
      w * M (normWord α (supported.compact hf)) := by
  have hg := ho_le _ (action_length z y α n (supported.compact hf))
  have hn := words_mono (by decide : 2 ≤ 3) (ho_le _ (norm_length α (supported.compact hf)))
  rw [ha.average hg,ha.average hn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  obtain ⟨a,hz,hy,hw⟩ := (hc s).1.2
  rw [← hz,← hy,← hw,action_value (base (hc s).1.1) a α hf]

end ChargeLimit.Born
