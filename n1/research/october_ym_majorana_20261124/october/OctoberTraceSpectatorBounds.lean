-- SPDX-License-Identifier: Apache-2.0
import OctoberScalarSpectatorTransfer
import YM.TraceExtension.Verse.Day

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Spec YM.Table YM.OPE YM.OPE.Orbits Filter Set
open scoped Topology

variable {G : Gauge} {C : Family G} {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- A pair of width r lies in the OPE room about its second insertion. -/
theorem pair_width_room (x : YM.Points 2) {r : ℝ} (hr : 0 < r) (width : Trace.Verse.width x = r) :
    WithinRoom r 1 1 x.ofLp (x 1) := by
  constructor
  · intro i
    change ‖x i - x 1‖ ≤ 1*r
    fin_cases i
    · change ‖x 0-x 1‖ ≤ 1*r
      rw [show ‖x 0-x 1‖ = r from width,one_mul]
    · simpa using hr.le
  · intro i j ne
    change 1*r ≤ ‖x i - x j‖
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · change 1*r ≤ ‖x 0-x 1‖
      rw [show ‖x 0-x 1‖ = r from width,one_mul]
    · change 1*r ≤ ‖x 1-x 0‖
      rw [norm_sub_rev,show ‖x 0-x 1‖ = r from width,one_mul]
    · exact (ne rfl).elim

/-- The selected vacuum comparison uses the complex two-point kernel in the
    displacement direction of the actual pair. -/
theorem selected_trace_pair (x : YM.Points 2) (separated : x ∈ conf 2) :
    observe (spectator F (some F.α.atPoint)) x.ofLp
      (names (S:=S) (d:=fun _ : Fin 2 => 4) (fun _ => TraceExtension.center F)) =
      TraceExtension.euclidean F (Trace.Verse.width x) := by
  rw [named_fin _ (spectate F (some F.α.atPoint)).laws.toSymmetric _ separated]
  exact Trace.Verse.axis_shape F x separated

/-- The common degree-three coefficient cancels with the selected trace pair.
    The radius is uniform in the direction, center, cleared word and viewer. -/
theorem trace_pair_spectator_error {J : Type} [Fintype J] {e : J → ℕ}
    (hg : G.Simple) (ope : Nonperturbative.Headline.SeparatedOPE F Q) (b : Labels S e) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : YM.Points 2), Trace.Verse.width x = r →
      ∀ (y : J → E4), ClearOf (x 1) y c → ∀ v : Viewers F,
      let A := observe (spectator F v) y (names b)
      ‖whole (S:=S) (spectator F v) x.ofLp (d:=fun _ : Fin 2 => 4) (fun _ => TraceExtension.center F) y b -
        TraceExtension.euclidean F r * A‖ ≤ (1+‖A‖) * r ^ (-4-ε) := by
  let a : Labels S (fun _ : Fin 2 => 4) := fun _ => TraceExtension.center F
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0), spectator_vacuum_remainder F Q
    hg ope a b zero_le_one one_pos hc hε] with r hr bound
  intro x width y hy v A
  have h := pair_width_room x hr width
  have sep := Trace.room_conf x (x 1) r 1 1 h hr one_pos
  have step := bound x.ofLp (x 1) h sep y hy v (some F.α.atPoint)
  have pairEq : observe (spectator F (some F.α.atPoint)) x.ofLp (names a) =
      TraceExtension.euclidean F r :=
    (selected_trace_pair F x sep).trans (congrArg (TraceExtension.euclidean F) width)
  have power : (4-weight (fun _ : Fin 2 => 4)-ε) = -4-ε := by
    norm_num [weight,Fin.sum_univ_two]
  calc
    _ = ‖whole (spectator F v) x.ofLp a y b -
        observe (spectator F (some F.α.atPoint)) x.ofLp (names a) * A‖ :=
      congrArg (fun z : ℂ => ‖whole (spectator F v) x.ofLp a y b - z*A‖) pairEq.symm
    _ ≤ (1+‖A‖) * r ^ (4-weight (fun _ : Fin 2 => 4)-ε) := step
    _ = _ := congrArg (fun t : ℝ => (1+‖A‖)*r^t) power

end OctoberRecovery
#print axioms OctoberRecovery.pair_width_room
#print axioms OctoberRecovery.selected_trace_pair
#print axioms OctoberRecovery.trace_pair_spectator_error
