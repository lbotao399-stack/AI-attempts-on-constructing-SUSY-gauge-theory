import ChargeLimit.MixingCommon
import ChargeLimit.MixingLinear

/-! The criterion uses the normalized breaking on a single sequence of clover coefficients. The two chiral sequences can approach one another projectively. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

def Together (R : Factors) (r : ℕ → ℂ) :=
  ∀ α : Component, Tendsto (fun n => gap (R α.val n) (r n)) atTop (𝓝 0)

def RelativeSmall (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (R : Factors) (M : Auxiliary L) : Prop :=
  ∀ p : Slot B, Tendsto (fun n => probe B L hc M p n / (size (R p.1.val n):ℂ))
    atTop (𝓝 0)

variable {R : Factors}

lemma relative_iff (h : Cube.Calibration L G) (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (hc : Together R r) :
    RelativeSmall B L hl.cutoff R (family L G 1 R) ↔
      Passes (column B L hl.cutoff G 1 0) (column B L hl.cutoff G 0 1) r := by
  have hg := measured_columns B h hl ht
  unfold RelativeSmall Passes
  refine forall_congr' fun p => ?_
  rw [← switch_iff (hg.first p) (hg.second p) (hc p.1)]
  apply tendsto_congr'
  filter_upwards [linear_eventually h hl 1 R p] with n hn
  simp only [hn,Pi.one_apply,one_mul,relative]

theorem Together.finite (h : Together R r) (hr : Tendsto r atTop (𝓝 y)) (α : Component) :
    Tendsto (R α.val) atTop (𝓝 y) := common (h α) hr

lemma together_const (r : ℕ → ℂ) : Together (fun _ => r) r :=
  fun _ => by simp [gap]

end ChargeLimit.Mixing
