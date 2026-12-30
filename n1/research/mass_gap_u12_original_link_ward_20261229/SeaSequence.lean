import XuGap.SeaStage
import XuGap.SeaAsymptotic

/-!
# The physical sequence and the remaining estimates

The fixed type I indexes a finite family of incidences. Both the
history space and the lattice side are allowed to change. No common
probability space, eigenspace basis or spectral partition is assumed.
-/

noncomputable section
open MeasureTheory Filter Topology XuGap.Measured.Window
namespace XuGap.Measured.Sea

structure Trial (I : Type) where
  n : ℕ
  [nz : NeZero n]
  Ω : Type
  [space : MeasurableSpace Ω]
  S : Experiment n I Ω
  p : Sizes

attribute [local instance] Trial.nz Trial.space

variable {I : Type} [Fintype I] (t : Trial I) (l : List I)

def Trial.stage := t.S.stage t.p l

theorem Trial.error_eq :
    (t.stage l).errorCost = ∫ z, t.S.error t.p z ∂t.S.μ := rfl

theorem Trial.env_eq :
    (t.stage l).envelopeCost = ∫ z, t.S.intact l z ∂t.S.μ := rfl

theorem Trial.env_nonneg : 0 ≤ (t.stage l).envelopeCost := by
  rw [Trial.env_eq]
  apply integral_nonneg
  intro z
  change 0 ≤ ∑ a ∈ subwords l, ‖(t.S.draw z).full a‖
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

structure Estimates (θ : ℝ) (T : ℕ → Trial I) (l : List I) : Prop where
  scales : Scales θ (fun k => (T k).p) (fun k => (T k).S.m)
  prepare : ∀ᶠ k in atTop, (T k).S.Prepared (T k).p
  paid : ∀ i, Rapid θ (fun k => (T k).S.average i)
  intact : ∃ B, ∀ᶠ k in atTop, ∀ a, List.Sublist a l →
    (∫ z, ‖((T k).S.draw z).full a‖ ∂(T k).S.μ) ≤ B

variable {θ : ℝ} {T : ℕ → Trial I} {l} (h : Estimates θ T l)
include h

theorem Estimates.budget :
    Rapid θ (fun k => (T k).S.budget (T k).p) :=
  h.scales.budget (fun i k => (T k).S.average i) h.paid

theorem Estimates.variation :
    Rapid θ (fun k => ((T k).stage l).errorCost) := by
  apply h.budget.mono
  filter_upwards [h.prepare] with k hk
  rw [Trial.error_eq,abs_of_nonneg (integral_nonneg ((T k).S.error_nonneg (T k).p))]
  exact hk.error_total.trans (le_abs_self _)

theorem Estimates.envelope :
    ∃ C, ∀ᶠ k in atTop, |((T k).stage l).envelopeCost| ≤ C := by
  obtain ⟨B,hB⟩ := h.intact
  refine ⟨(subwords l).card * B,?_⟩
  filter_upwards [h.prepare,hB] with k hk ht
  rw [abs_of_nonneg ((T k).env_nonneg l),Trial.env_eq]
  exact hk.intact_le l ht

theorem Estimates.pass : Passage θ (fun k => (T k).stage l) :=
  ⟨h.scales.exponent,(h.prepare.and h.scales.delay).mono fun _ hk => hk.1.valid hk.2 l,
    h.scales.normal,h.scales.word l.length,h.variation,h.scales.shrink,h.envelope⟩

theorem Estimates.low :
    Tendsto (fun k => ((T k).stage l).discrepancy) atTop (𝓝 0) :=
  h.pass.low

theorem Estimates.high {r : ℕ} (hr : 0 < r) (q : ℕ → Fin r → I × I) :
    Tendsto (fun k => ((T k).stage l).totalHigh (q k)) atTop (𝓝 0) :=
  h.pass.high hr q (h.prepare.mono fun k hk => hk.regular.high_meas l (q k))

theorem Estimates.test (v : ∀ k, (T k).Ω → ℂ)
    (hv : ∀ᶠ k in atTop, AEMeasurable (v k) (T k).S.μ ∧
      ∀ᵐ z ∂(T k).S.μ, ‖v k z‖ ≤ 1) :
    Tendsto (fun k => ((T k).stage l).after (v k) - ((T k).stage l).before (v k))
      atTop (𝓝 0) :=
  h.pass.test v ((h.prepare.and hv).mono fun k hk => hk.1.test l (v k) hk.2.1 hk.2.2)

#print axioms XuGap.Measured.Sea.Trial
#print axioms XuGap.Measured.Sea.Trial.stage
#print axioms XuGap.Measured.Sea.Trial.error_eq
#print axioms XuGap.Measured.Sea.Trial.env_eq
#print axioms XuGap.Measured.Sea.Trial.env_nonneg
#print axioms XuGap.Measured.Sea.Estimates
#print axioms XuGap.Measured.Sea.Estimates.budget
#print axioms XuGap.Measured.Sea.Estimates.variation
#print axioms XuGap.Measured.Sea.Estimates.envelope
#print axioms XuGap.Measured.Sea.Estimates.pass
#print axioms XuGap.Measured.Sea.Estimates.low
#print axioms XuGap.Measured.Sea.Estimates.high
#print axioms XuGap.Measured.Sea.Estimates.test

end XuGap.Measured.Sea
