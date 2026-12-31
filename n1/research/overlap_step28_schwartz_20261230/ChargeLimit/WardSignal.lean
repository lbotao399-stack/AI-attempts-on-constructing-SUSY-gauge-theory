import ChargeLimit.WardReflected

/-! Reflected signal built out of a single regulator's breaking
insertions. Both current factors can depend on that regulator. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}

def signal (L : Regulators) (hc : IsCutoff L.c) (A : ℕ → Coefficients)
    (α : Fin 4) (w : Window) (n : ℕ) : ℝ :=
  (∑ ν, ∑ d, star (timeFactor d * A n ν α d) * ∑ a, conjugation d a *
    (breakingSequence L hc A α (first a)
      (packetTest (twoSlots (across w.plane (partialTest w.test ν)) w.test)) n /
        timeFactor a)).re

lemma mark_eq (z y : ℂ) (ν α : Fin 4) (d : Paper.Field) :
    timeFactor d * euclideanRows z y ν α d = mark z y ν α d := by
  rw [← wick_current,wickRows,mark,← mul_assoc,mul_div_cancel₀ _ (time_ne d)]

lemma mark_limit (ha : Approaches A (euclideanRows z y)) (ν α : Fin 4) (d : Paper.Field) :
    Tendsto (fun n => star (timeFactor d * A n ν α d)) atTop
      (𝓝 (star (mark z y ν α d))) := by
  rw [← mark_eq]
  exact ((ha ν α d).const_mul _).star

theorem mixed_from_lattice (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (ha : Approaches A (euclideanRows z y)) (α : Fin 4) (a : Paper.Field)
    (hf : Late t f) (hg : Early t g) :
    Tendsto (fun n => breakingSequence L hl.cutoff A α (first a)
      (packetTest (twoSlots f g)) n / timeFactor a) atTop
      (𝓝 (mixed D z y α a f g)) := by
  have he := (breaking_limit hl ht ha α (first a) (before hf hg).ordered2).div_const (timeFactor a)
  rw [divergence_mixed D z y α a hf.1 hg.1,mul_div_cancel_left₀ _ (time_ne a)] at he
  exact he

theorem signal_limit (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (ha : Approaches A (euclideanRows z y)) (α : Fin 4) (w : Window) :
    Tendsto (signal L hl.cutoff A α w) atTop (𝓝 (readAt D z y α w)) := by
  unfold signal readAt score
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_finsetSum _ fun ν _ => tendsto_finsetSum _ fun d _ =>
      (mark_limit ha ν α d).mul (tendsto_finsetSum _ fun a _ =>
        (mixed_from_lattice hl ht ha α a (w.early.diff ν).across w.early).const_mul
          (conjugation d a)))

end ChargeLimit.LatticeWard
