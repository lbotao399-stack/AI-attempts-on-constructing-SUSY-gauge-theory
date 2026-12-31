import ChargeLimit.BornLinear
import ChargeLimit.BornFit

/-! The fitted sequence annihilates the reference itself exactly
at all sufficiently fine cutoffs. Other tests still require estimates. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}
open GNS
variable {A C : ℕ → Coefficients} {G : ℕ → Cube.Normalizer}
variable {a b : ℕ → ℂ}

def tune (s : ℂ → ℂ → ℕ → ℂ) := adjust (s 1 0) (s 0 1)

lemma cancel_tuned {s : ℂ → ℂ → ℕ → ℂ} (h : Columns D q (s 1 0) (s 0 1))
    (hq : Witness D q) (z : ℂ)
    (he : ∀ᶠ n in atTop, ∀ y, s z y n = z * s 1 0 n + y * s 0 1 n) :
    ∀ᶠ n in atTop, s z (z * tune s n) n = 0 := by
  filter_upwards [h.cancel hq z,he] with n hn hu
  rw [hu]
  exact hn

theorem exact_signed (hl : L.Scaling) (ht : ConvergesAt L D 2) (hq : Witness D q) (z : ℂ) :
    ∀ᶠ n in atTop, signed L hl.cutoff q z (z * tune (signed L hl.cutoff q) n) n = 0 := by
  apply cancel_tuned (signed_columns hl ht hq.1) hq
  filter_upwards [hl.coupling.eventually (eventually_gt_atTop 0)] with n hn
  exact signed_linear hl hq.1 n (ne_of_gt hn) z

theorem exact_clover (hl : L.Scaling) (ht : ConvergesAt L D 2) (h : Cube.Calibration L G)
    (hq : Witness D q) (z : ℂ) :
    ∀ᶠ n in atTop, clover L hl.cutoff G q z
      (z * tune (clover L hl.cutoff G q) n) n = 0 := by
  apply cancel_tuned (clover_columns hl ht h hq.1) hq
  filter_upwards [hl.coupling.eventually (eventually_gt_atTop 0)] with n hn
  exact clover_linear hl h.equivariant hq.1 n (ne_of_gt hn) z

theorem compatible (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (h : Cube.Calibration L G) (hq : Witness D q) :
    Tendsto (fun n => tune (clover L hl.cutoff G q) n - tune (signed L hl.cutoff q) n)
      atTop (𝓝 0) := by
  simpa only [sub_self] using! ((clover_columns hl ht h hq.1).limit hq).sub
    ((signed_columns hl ht hq.1).limit hq)

end ChargeLimit.Born
