-- SPDX-License-Identifier: Apache-2.0
import OctoberTraceSpectatorBounds
import OctoberTraceWeight

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Spec YM.Table YM.OPE YM.OPE.Orbits Filter Set
open scoped Topology

variable {G : Gauge} {C : Family G} {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- At arbitrary moving centers and directions, a fixed cleared exterior word
    receives the trace coefficient times its expectation in its own viewer. -/
theorem trace_with_cleared_word {J : Type} [Fintype J] {e : J → ℕ}
    (hg : G.Simple) (ope : Nonperturbative.Headline.SeparatedOPE F Q) (z : ℂ)
    (trace : Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • TraceExtension.euclidean F r)
      (𝓝[>] 0) (𝓝 z))
    (b : Labels S e) (y : J → E4) (v : Viewers F) (x : ℝ → YM.Points 2) {c : ℝ} (hc : 0 < c)
    (width : ∀ᶠ r : ℝ in 𝓝[>] 0, Trace.Verse.width (x r) = r)
    (clear : ∀ᶠ r : ℝ in 𝓝[>] 0, ClearOf (x r 1) y c) :
    let A := observe (spectator F v) y (names b)
    Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • whole (S:=S) (spectator F v) (x r).ofLp
      (d:=fun _ : Fin 2 => 4) (fun _ => TraceExtension.center F) y b) (𝓝[>] 0)
      (𝓝 (z*A)) := by
  intro A
  let a : Labels S (fun _ : Fin 2 => 4) := fun _ => TraceExtension.center F
  apply trace_weighted_product (f:=fun r => whole (spectator F v) (x r).ofLp a y b)
    (g:=TraceExtension.euclidean F) A z trace
  filter_upwards [width, clear, trace_pair_spectator_error F Q hg ope b hc
    (show (0:ℝ)<1/2 by norm_num)] with r hw hy bound
  exact bound (x r) hw y hy v

end OctoberRecovery
#print axioms OctoberRecovery.trace_with_cleared_word
