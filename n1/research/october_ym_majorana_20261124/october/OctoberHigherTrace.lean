-- SPDX-License-Identifier: Apache-2.0
import YM.TraceExtension.Endpoint

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace YM.OctoberReview
open Filter Set Spec Climb Trace Trace.Over Trace.Pilot TraceExtension
open Next.UVStress MergeProof.East Next.Rank Terrace
open scoped Topology ContDiff
variable {G : Gauge} {C : Family G} {f : Extraction.Order} {S : Table C.book}
variable (F : Final C f S) (h : G.Simple)
variable {H : (Bel C.book).Hierarchy} {l : Ultrafilter (ℕ × ℕ)} {Z : Arch C}
variable {J : Scaling S} {V : ∀ i, Vane C i}

include h

/-- The Wilson logarithm takes each fixed centering of the physical trace to
    minus the original Maxwell scalar in the same moving field frame. -/
theorem log_trace_label (hs : Scribe f J V Z F.sector l F.room.kernel H) (T : Table C.book) :
    Tendsto (ZoomValue J (LogZoom J) (theta T F.sector.energy)) atTop (𝓝 (-OScale C.book)) := by
  have hβ := (Gauge.slopeConstant_pos h).ne'
  have coeff : G.slopeConstant⁻¹ * (4 * d2 G) = -1 := by
    have hd : d2 G = -(G.slopeConstant / 4) := by rw [force_b, beta_eq]; ring
    rw [hd]; field_simp [hβ]
  have limit := hs.clock.smul (hs.goal T)
  rw [smul_smul, coeff, neg_one_smul] at limit
  apply limit.congr'
  filter_upwards [hs.grows.eventually_gt_atTop 0] with i hi
  let u := (J.U i 4).symm
  change (LogZoom J i / BQ Z V i) • u ((BQ Z V i * J.r i ^ 4) • _) =
    u ((LogZoom J i * J.r i ^ 4) • _)
  have linear (c : ℝ) (v : S.Field 4) : u (c • v) = c • u v :=
    (u.toLinearMap.restrictScalars ℝ).map_smul c v
  rw [← linear, smul_smul]
  have cancel : (LogZoom J i / BQ Z V i) * (BQ Z V i * J.r i ^ 4) =
      LogZoom J i * J.r i ^ 4 := by field_simp [hi.ne']
  rw [cancel]

/-- Both physical stress and logarithmically rescaled trace insertions use the
    same field frame. The iteration order counts derivatives in the shape. -/
theorem stress_trace_jets_at_all_lengths (result : Trace.Target.Result.{0} F h)
    {n : ℕ} (slots : Fin n → Table C.book ⊕ (Axis × Axis)) (j : ℕ) (K : Set (Points n))
    (compact : IsCompact K) (separated : K ⊆ conf n) (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ r in trail, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => S.classMoment S (fun _ => 4) (r • y)
        (fun i => (slots i).elim
          (fun T => (Real.log r⁻¹ * r ^ 4) • theta T F.sector.energy)
          (fun ab => r ^ 4 • reCenter S F.sector.energy ab.1 ab.2))) x -
        iteratedFDeriv ℝ j (fun y => (Bel C.book).classMoment (Bel C.book)
          (fun _ => 4) y (fun i => (slots i).elim (fun _ => -OScale C.book)
            (fun ab => standard4 C ab.1 ab.2))) x‖ ≤ ε := by
  obtain ⟨H,Z,l,bliss,_,_⟩ := result.stress
  by_contra bad
  obtain ⟨s,shrinks,fails⟩ := contradictionTrail _ bad
  obtain ⟨a,_,J,hr,V,hs⟩ := bliss.picks s (shrinks.mono_right nhdsWithin_le_nhds)
    (fun i => (fails i).1)
  let actual (r : ℝ) (i : Fin n) : S.Field 4 := (slots i).elim
    (fun T => (Real.log r⁻¹ * r ^ 4) • theta T F.sector.energy)
    (fun ab => r ^ 4 • reCenter S F.sector.energy ab.1 ab.2)
  let v (k : ℕ) (i : Fin n) := (J.U k 4).symm (actual (J.r k) i)
  let target (i : Fin n) := (slots i).elim (fun _ => -OScale C.book)
    (fun ab => standard4 C ab.1 ab.2)
  have labels (i : Fin n) : Tendsto (fun k => v k i) atTop (𝓝 (target i)) := by
    cases eq : slots i with
    | inl T =>
      simpa only [v,actual,target,eq,Sum.elim_inl] using log_trace_label F h hs T
    | inr ab =>
      have lim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs.main ab.1) ab.2
      simp only [target,eq,Sum.elim_inr]
      apply lim.congr
      intro k
      simp only [v,actual,eq,Sum.elim_inr]
      let u := (J.U k 4).symm
      exact ((u.toLinearMap.restrictScalars ℝ).map_smul _ _).symm
  obtain ⟨P,_,_,_,_,_⟩ := stages (C := C) h
  have along := travels_jet F.room.kernel F.phase.transport.derivatives H P.lit.pales
    J hs.monorail.approach (t := fun _ : Fin n => 4) v target labels j K compact separated ε positive
  obtain ⟨k,hk⟩ := along.exists
  apply (fails (a k)).2
  rw [← show J.r k = s (a k) from congrFun hr k]
  intro x hx
  change ‖iteratedFDeriv ℝ j (fun y => S.classMoment S (fun _ => 4) (J.r k • y)
    (actual (J.r k))) x - iteratedFDeriv ℝ j (fun y => (Bel C.book).classMoment
    (Bel C.book) (fun _ => 4) y target) x‖ ≤ ε
  have eq (i : Fin n) : J.U k 4 (v k i) = actual (J.r k) i := LinearEquiv.apply_symm_apply ..
  change ‖iteratedFDeriv ℝ j (fun y => S.classMoment S (fun _ => 4) (J.r k • y)
    (fun i => actual (J.r k) i)) x - _‖ ≤ ε
  simp_rw [← eq]
  exact hk x hx

/-- Locally uniform, arbitrary finite order in the rescaled position variables.
    Each slot can use its own fixed table to center the stress trace. -/
theorem trace_jets_at_all_lengths (result : Trace.Target.Result.{0} F h)
    {n : ℕ} (T : Fin n → Table C.book) (j : ℕ) (K : Set (Points n))
    (compact : IsCompact K) (separated : K ⊆ conf n) (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ r in trail, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => S.classMoment S (fun _ => 4) (r • y)
        (fun i => (Real.log r⁻¹ * r ^ 4) • theta (T i) F.sector.energy)) x -
        iteratedFDeriv ℝ j (fun y => (Bel C.book).classMoment (Bel C.book)
          (fun _ => 4) y (fun _ : Fin n => -OScale C.book)) x‖ ≤ ε :=
  stress_trace_jets_at_all_lengths F h result (fun i => Sum.inl (T i)) j K compact separated ε positive

end YM.OctoberReview
#print axioms YM.OctoberReview.log_trace_label
#print axioms YM.OctoberReview.stress_trace_jets_at_all_lengths
#print axioms YM.OctoberReview.trace_jets_at_all_lengths
