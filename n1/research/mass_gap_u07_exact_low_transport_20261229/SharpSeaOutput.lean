import XuGap.SharpLowField
import XuGap.SharpSeaBounds
import XuGap.SharpSeaBorel

/-!
# The actual coefficient on the smaller output

The original observer is normalized before any spectral cut. This
coefficient uses the same counting convention as the original input.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea
namespace XuGap.SharpLow

variable {n k : ℕ} [NeZero n] (U : Config n) (B : Fine n →ₗ[ℂ] Fine k)
    (q : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1) (u : Slot n → ℂ)

def output := pull (fromOutput hc hc' B (bottom q U)) u

theorem read_coefficient :
    pull (normalized B) (output U B q hc hc' u) =
      pull (reconstruct U B q hc hc') u := by
  rw [output,pull_comp]
  apply congrArg (fun F : Fine n →ₗ[ℂ] Fine n => pull F u)
  apply LinearMap.ext
  intro x
  exact same_input hc hc' (bottom q U) (retained_orthogonal B) x

variable {L : ℝ} (hl : 0 ≤ L) (hk : 1 ≤ (1-c^2)*L^2)

include hl hk

theorem output_cap : len (output U B q hc hc' u) ≤ L * len u :=
  bounded_row hc hc' hl hk _ (output_bound hc hc' B (bottom q U)) u

theorem recovered_cap (x : Fine n) : ‖reconstruct U B q hc hc' x‖ ≤ L * ‖x‖ :=
  root_bound hc hc' hl hk x _ (norm_full hc hc' (bottom q U) (retained_orthogonal B) x)

omit hl hk in
theorem output_borel {Ω : Type} [MeasurableSpace Ω]
    {v : Ω → Config n} {A : Ω → Fine n →ₗ[ℂ] Fine k} {w : Ω → Slot n → ℂ}
    (hv : Measurable v) (ha : Borel A) (hw : Measurable w) :
    Measurable (fun ω => output (v ω) (A ω) q hc hc' (w ω)) :=
  ((reconstruct_borel q hc hc' hv ha).comp ha.normal.adj).pull_row hw

#print axioms XuGap.SharpLow.output
#print axioms XuGap.SharpLow.read_coefficient
#print axioms XuGap.SharpLow.output_cap
#print axioms XuGap.SharpLow.recovered_cap
#print axioms XuGap.SharpLow.output_borel

end XuGap.SharpLow
