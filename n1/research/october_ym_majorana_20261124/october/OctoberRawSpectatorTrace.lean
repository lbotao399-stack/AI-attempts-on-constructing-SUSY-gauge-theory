-- SPDX-License-Identifier: Apache-2.0
import OctoberTraceSpectatorSites
import OctoberWilsonCeilingSites
import SU2Dimension
import ConcreteSU2
import TraceBridge

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.Table YM.OPE YM.OPE.Orbits YM.Extraction YM.Lattice YM.FullVolume
open Set Filter Metric Function YMReview.Acceptance
open scoped Topology

/-- The ordinary Wilson integral of the fixed two-trace word with its exterior
    insertions recovers the same spectator expectation in the unselected table. -/
theorem raw_spectator_trace {C : Family su2.core} {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (accepted : Accepted su2Simple F) (bounds : FixedBounds C)
    {J : Type} [Fintype J] {e : J → ℕ} (b : Labels S e) (y : J → E4) (x : ℝ → YM.Points 2)
    {c : ℝ} (hc : 0 < c) (width : ∀ᶠ r : ℝ in 𝓝[>] 0, Trace.Verse.width (x r) = r)
    (clear : ∀ᶠ r : ℝ in 𝓝[>] 0, ClearOf (x r 1) y c) :
    let a : Labels S (fun _ : Fin 2 => 4) := fun _ => TraceExtension.center F
    let v := beside (names a) (names b) ∘ runNames (Fin 2 ⊕ J)
    let X := fun r => points (beside (x r).ofLp y ∘ runNames (Fin 2 ⊕ J))
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      dist ((r^8*(Real.log (r⁻¹))^2) • (wilsonFamily C).finiteMoment N (p.per k) v
        (wrap _ ∘ address (C.S.a N) (X r)))
        (((9/Real.pi^4 : ℝ):ℂ)*observe S y (names b)) < ε := by
  intro a v X ε hε
  obtain ⟨_,Q,_,_,props,_,_,_,_,ope,_⟩ := accepted.source
  have radial : Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • TraceExtension.euclidean F r)
      (𝓝[>] 0) (𝓝 ((9/Real.pi^4 : ℝ):ℂ)) := by
    rw [← YM.OctoberReview.su2_trace_color_factor]
    exact props.nonfree.shortDistance
  have continuum := trace_with_cleared_word F Q (GaugeGroup.coreSimple su2Simple) ope _ radial b y none x hc width clear
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),width,clear,
    Metric.tendsto_nhds.mp continuum ε hε] with r hr small hrWidth outside hLimit
  have pair := pair_width_room (x r) hr hrWidth
  have sep : Injective (beside (x r).ofLp y) := by
    refine beside_distinct.mpr ⟨Trace.room_conf (x r) (x r 1) r 1 1 pair hr one_pos,?_,?_⟩
    · intro i j eqn
      by_contra ne
      have h := outside.spread i j ne
      rw [eqn,sub_self,norm_zero] at h
      exact hc.not_ge h
    intro i j eqn
    have h := pair.span i
    change ‖x r i - x r 1‖ ≤ 1*r at h
    have eqn' : x r i = y j := eqn
    rw [eqn',norm_sub_rev,one_mul] at h
    exact small.not_ge ((outside.openSpace j).trans h)
  have valid : X r ∈ conf _ := runs_conf.mpr sep
  let z := (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v) (X r)
  have same : z = whole (spectator F none) (x r).ofLp a y b := by
    change S.useAt S (X r) (S.classTokens ∘ v) = _
    rw [S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) valid v,whole_observed]
    exact (S.readAt v (X r)).symm
  let W := r^8*(Real.log (r⁻¹))^2
  let L : ℂ := ((9/Real.pi^4 : ℝ):ℂ)*observe S y (names b)
  have inside : W • z ∈ Metric.ball L ε := by
    rw [same]
    exact hLimit
  have cont : Continuous (fun u : ℂ => W • u) := continuous_const_smul W
  obtain ⟨δ,hδ,close⟩ := Metric.mem_nhds_iff.mp ((Metric.isOpen_ball.preimage cont).mem_nhds inside)
  filter_upwards [projected_ceiling_sites F Q accepted bounds v (X r) valid δ hδ] with k bound
  exact bound.mono fun N hN => close hN

end OctoberRecovery
#print axioms OctoberRecovery.raw_spectator_trace
