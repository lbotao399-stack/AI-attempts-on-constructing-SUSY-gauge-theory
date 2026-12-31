import ChargeLimit.WardCalibrate
import ChargeLimit.WardOneSided

/-! The auxiliary current occurs on just one side of the reflection
plane. Its coefficient sequence is never conjugated to make the
other insertion. That one uses the fixed external current rows. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest TestFamily conserved)
open Tubes
variable {L : Regulators} {M : Auxiliary L} {k : ℕ}
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}

def auxSignal (L : Regulators) (hc : IsCutoff L.c) (M : Auxiliary L) (z y : ℂ)
    (α : Fin 4) (w : Window) (n : ℕ) : ℝ :=
  (∑ ν, ∑ d, star (mark z y ν α d) * ∑ a, conjugation d a *
    (measuredSequence L hc M α (Fin.last 1) (first a)
      (packetTest (twoSlots (across w.plane (partialTest w.test ν)) w.test)) n /
        timeFactor a)).re

def AuxSmall (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) (M : Auxiliary L)
    (z y : ℂ) :=
  ∀ (α : Component) (i : Address B), Recurrent (auxSignal L hc M z y α.val (window B i))

lemma aux_mixed (hl : L.Scaling) (hj : ∀ n, Admissible (M n))
    (hc : Calibrated L M D (euclideanRows z y) α (Fin.last 1) (first a))
    (hf : Late t f) (hg : Early t g) :
    Tendsto (fun n => measuredSequence L hl.cutoff M α (Fin.last 1) (first a)
      (packetTest (twoSlots f g)) n / timeFactor a) atTop
      (𝓝 (mixed D z y α a f g)) := by
  have he := (hc.divergence hl hj (before hf hg).ordered2).div_const (timeFactor a)
  rw [show divergenceAt D (euclideanRows z y) α (Fin.last 1) (first a)
        (packetTest (twoSlots f g)) =
      divergenceTest D (euclideanRows z y) α (first a) (packetTest (twoSlots f g)) by
        simp only [divergenceAt,divergenceTest,signed_last,place_last],
    divergence_mixed D z y α a hf.1 hg.1,mul_div_cancel_left₀ _ (time_ne a)] at he
  exact he

theorem aux_limit (hl : L.Scaling) (hj : ∀ n, Admissible (M n))
    (hc : ∀ a, Calibrated L M D (euclideanRows z y) α (Fin.last 1) (first a))
    (w : Window) :
    Tendsto (auxSignal L hl.cutoff M z y α w) atTop (𝓝 (readAt D z y α w)) := by
  unfold auxSignal readAt score
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_finsetSum _ fun ν _ => tendsto_finsetSum _ fun d _ =>
      (tendsto_finsetSum _ fun a _ =>
        (aux_mixed hl hj (hc a) (w.early.diff ν).across w.early).const_mul
          (conjugation d a)).const_mul _)

end ChargeLimit.LatticeWard
