-- SPDX-License-Identifier: Apache-2.0
import YM.Trace2.Transfer
import TraceBridge
import ConcreteSU2
import SU2Dimension
import AcceptanceSpec
import OctoberWeightedWilsonProbes

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE YM.OPE.Orbits Filter Set MeasureTheory
open scoped Topology

theorem timePair_room {r : ℝ} (hr : 0 < r) :
    WithinRoom r 1 1 (Hierarchy.timePair r).ofLp (Hierarchy.timePair r 1) := by
  let x := Hierarchy.timePair r
  have diff : x 0 - x 1 = (-r) • YM.basis YM.timeAxis := by
    change TraceExtension.opposed r 0 - TraceExtension.opposed r 1 = _
    ext1 i
    fin_cases i <;> simp [TraceExtension.opposed, Bid.bothH, Boundary.place, TraceExtension.pairH, YM.position]
    · change (0:ℝ)-0= -(0:ℝ); ring
    · change (0:ℝ)-0= -(0:ℝ); ring
    change -(r/2)-r/2=-r; ring
  have width : ‖x 0 - x 1‖ = r := by
    rw [diff,norm_smul,norm_neg,Real.norm_of_nonneg hr.le,YM.basis_norm,mul_one]
  constructor
  · intro i
    change ‖x i - x 1‖ ≤ 1*r
    fin_cases i
    · change ‖x 0-x 1‖ ≤ 1*r
      rw [width,one_mul]
    · simpa using hr.le
  · intro i j ne
    change 1*r ≤ ‖x i-x j‖
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · change 1*r ≤ ‖x 0-x 1‖
      rw [width,one_mul]
    · rw [norm_sub_rev,one_mul]; exact width.ge
    · exact (ne rfl).elim

theorem timePair_separated {r : ℝ} (hr : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 :=
  Trace.room_conf _ _ _ _ _ (timePair_room hr) hr one_pos

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

theorem grade_four_two_view_bound (H : Services C p S) (a : S.Field 4) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v w : Viewers F,
      ‖(hierarchy F Q).correlation v (fun _ : Fin 2 => ⟨4,a⟩) (Hierarchy.timePair r) -
        (hierarchy F Q).correlation w (fun _ : Fin 2 => ⟨4,a⟩) (Hierarchy.timePair r)‖ ≤
        2 * r ^ (-7.5 : ℝ) := by
  obtain ⟨P,hP⟩ := Prescription.chosen F.room.kernel.laws.toSymmetric F.phase.transport.injection
  let b := fun _ : Fin 2 => (⟨4,S.representative 4 a⟩ : C.book.Token)
  have he := Trace.vacuum_error F P (one_radius F hP H) H.simpleGate b
    (x := fun r => (Hierarchy.timePair r).ofLp) (o := fun r => Hierarchy.timePair r 1)
    1 1 0.5 zero_le_one one_pos (by norm_num)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0), he] with r hr h
  intro v w
  have bound := h (timePair_room hr) v w
  have hx : Hierarchy.timePair r ∈ YM.conf 2 := timePair_separated hr
  rw [named_fin _ (spectate F v).laws.toSymmetric _ hx,
      named_fin _ (spectate F w).laws.toSymmetric _ hx] at bound
  have expo : (1 - (sigma b : ℝ) - 0.5) = -7.5 := by
    norm_num [sigma,b,Fin.sum_univ_two]
  rw [expo] at bound
  exact bound

/-- The published selected-centered field retains its coefficient in every viewer,
    including the unselected Wilson hierarchy. -/
theorem trace_limit_in_viewer (H : Services C p S) (trace : (hierarchy F Q).TraceTest)
    (v : Viewers F) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) •
      (hierarchy F Q).correlation v (fun _ : Fin 2 => ⟨4,TraceExtension.center F⟩) (Hierarchy.timePair r))
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) := by
  apply trace.shortDistance.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (Trace.log_weight_rate 0)
  filter_upwards [grade_four_two_view_bound F Q H (TraceExtension.center F)] with r hr
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]
  rw [mul_zero,zero_add]
  change |r^8 * (Real.log (r⁻¹))^2| *
    ‖(hierarchy F Q).correlation (some F.α.atPoint)
        (fun _ : Fin 2 => ⟨4,TraceExtension.center F⟩) (Hierarchy.timePair r) - _‖ ≤ _
  exact mul_le_mul_of_nonneg_left (hr (some F.α.atPoint) v) (abs_nonneg _)

private theorem zero_trace_eq : Trace.theta F 0 = TraceExtension.stressTrace F.sector.energy := by
  simp [Trace.theta,Trace.withoutMean,TraceExtension.stressTrace]

private theorem centering_read (v w : Viewers F) (x : YM.Points 2) :
    Trace.traceEta F v x (Trace.massCenter F w) (Trace.massCenter F w) =
      (hierarchy F Q).correlation v (fun _ : Fin 2 =>
        ⟨4,TraceExtension.theta (spectator F w) F.sector.energy⟩) x := by
  unfold Trace.traceEta
  rw [show ![Trace.theta F 0 - (Trace.massCenter F w : ℂ) • S.unit 4,
    Trace.theta F 0 - (Trace.massCenter F w : ℂ) • S.unit 4] =
    (fun _ : Fin 2 => Trace.theta F 0 - (Trace.massCenter F w : ℂ) • S.unit 4) by
      funext i; fin_cases i <;> rfl]
  rw [Trace.massCenter_eq,zero_trace_eq]
  rfl

/-- Exact difference between the two choices of subtraction in the same state. -/
theorem two_trace_centerings (v w : Viewers F) (x : YM.Points 2) (hx : x ∈ YM.conf 2) :
    (hierarchy F Q).correlation v (fun _ : Fin 2 =>
      ⟨4,TraceExtension.theta (spectator F w) F.sector.energy⟩) x =
    (hierarchy F Q).correlation v (fun _ : Fin 2 =>
      ⟨4,TraceExtension.theta (spectator F v) F.sector.energy⟩) x +
      ((Trace.massCenter F v : ℂ) - (Trace.massCenter F w : ℂ))^2 := by
  rw [← centering_read F Q v w,← centering_read F Q v v,
    Trace.centered_formula F v hx (Trace.massCenter F w) (Trace.massCenter F w),
    Trace.centered_formula F v hx (Trace.massCenter F v) (Trace.massCenter F v)]
  ring

/-- Independently centering each state gives the same short-distance amplitude. -/
theorem connected_trace_limit_in_viewer (H : Services C p S) (trace : (hierarchy F Q).TraceTest)
    (v : Viewers F) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • (hierarchy F Q).correlation v
      (fun _ : Fin 2 => ⟨4,TraceExtension.theta (spectator F v) F.sector.energy⟩) (Hierarchy.timePair r))
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) := by
  apply trace.shortDistance.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
    Trace.log_agreement F H 1 1 ε hε zero_le_one one_pos] with r hr h
  have small := h (Hierarchy.timePair r) (Hierarchy.timePair r 1) (timePair_room hr)
    (some F.α.atPoint) v
  simp only [Trace.central,centering_read F Q] at small
  rw [Real.dist_0_eq_abs,abs_of_nonneg dist_nonneg,dist_eq_norm,← smul_sub]
  exact small

theorem su2_unselected_trace_limit {C : Family su2.core} {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (H : Services C p S) (trace : (hierarchy F Q).TraceTest) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • (hierarchy F Q).correlation none
      (fun _ : Fin 2 => ⟨4,TraceExtension.center F⟩) (Hierarchy.timePair r))
      (𝓝[>] 0) (𝓝 ((9 / Real.pi^4 : ℝ) : ℂ)) := by
  have factor : 3 * (Module.finrank ℝ su2.lieAlgebra : ℝ) / Real.pi^4 = 9 / Real.pi^4 :=
    YM.OctoberReview.su2_trace_color_factor
  rw [← factor]
  exact trace_limit_in_viewer F Q H trace none

/-- The accepted same-family witness supplies both the OPE service and the selected
    trace normalization; the two cutoff schedules depend on the prescribed probes. -/
theorem su2_wilson_trace_measurements {C : Family su2.core} {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (accepted : YMReview.Acceptance.Accepted su2Simple F)
    (ρ d : ℕ → ℝ) (positive : ∀ j, 0 < ρ j) (shrinks : Tendsto ρ atTop (𝓝[>] 0))
    (radius : ∀ j, 0 < d j) :
    ∃ (v : ℕ → Fin 2 → (wilsonFamily C).Token) (t : ℕ → WilsonFamily.SeparatedTest 2)
      (q N : ℕ → ℕ),
      (∀ j, S.classTokens ∘ v j = fun _ : Fin 2 => ⟨4,TraceExtension.center F⟩) ∧
      StrictMono q ∧ StrictMono N ∧
      (∀ j, tsupport (t j) ⊆ Metric.ball (Hierarchy.timePair (ρ j)) (d j) ∧
        (∀ y, 0 ≤ (t j y).re ∧ (t j y).im = 0) ∧ (∫ y, t j y) = 1) ∧
      ∀ M : ℕ → ℕ, (∀ᶠ j in atTop, N j ≤ M j) →
        Tendsto (fun j => (((ρ j)^8 * (Real.log ((ρ j)⁻¹))^2 : ℝ) : ℂ) *
          (wilsonFamily C).smear (M j) (p.per (q j)) (v j) (t j))
          atTop (𝓝 ((9 / Real.pi^4 : ℝ) : ℂ)) := by
  obtain ⟨_,Q,_,_,props,_,core,_⟩ := accepted.source
  apply weighted_lattice_probes props (fun _ => 2)
    (fun _ _ => ⟨4,TraceExtension.center F⟩) (fun j => Hierarchy.timePair (ρ j))
    (fun j => timePair_separated (positive j)) d radius
  simpa only [Function.comp_def,Complex.real_smul] using
    (su2_unselected_trace_limit F Q core.services props.nonfree).comp shrinks

end OctoberRecovery
#print axioms OctoberRecovery.su2_wilson_trace_measurements
#print axioms OctoberRecovery.grade_four_two_view_bound
#print axioms OctoberRecovery.trace_limit_in_viewer
#print axioms OctoberRecovery.two_trace_centerings
#print axioms OctoberRecovery.connected_trace_limit_in_viewer
#print axioms OctoberRecovery.su2_unselected_trace_limit
