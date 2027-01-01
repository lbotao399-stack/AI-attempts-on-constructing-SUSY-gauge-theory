import TargetContactJets.Bump

/-! Distributional contact identities can have a different null set for each test. Recover each point using countably many shrinking tests only. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem identify (p : Chart m) {f : Chart m → ℂ} (s : Continuous f)
    (h : ∀ᶠ n in atTop, (∫ q, approx p n q • f q) = 0) :
    f p = 0 := by
  by_contra t
  have e : 0 < ‖f p‖ / 2 := half_pos (norm_pos_iff.mpr t)
  obtain ⟨δ,b,d⟩ := Metric.continuousAt_iff.mp (s.continuousAt (x:=p)) _ e
  have L : Tendsto (fun n => (bump p n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,r,g⟩ := (h.and (L.eventually (gt_mem_nhds b))).exists
  have a := approx_bound p n f s (ε:=‖f p‖/2) (fun q w => by
    rw [← dist_eq_norm,dist_comm]
    exact (d (lt_trans w g)).le) r
  linarith

def Tested (μ : Measure Ω) (f : Ω → Chart m → ℂ) (U : Set (Chart m)) :=
  ∀ φ : Chart m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ᵐ x ∂μ, (∫ q, φ q • f x q) = 0

theorem identify_ae {p : Chart m} {f : Ω → Chart m → ℂ}
    (s : ∀ᵐ x ∂μ, Continuous (f x)) {U : Set (Chart m)}
    (h : Tested μ f U) (u : U ∈ 𝓝 p) :
    ∀ᵐ x ∂μ, f x p = 0 := by
  have a : ∀ᵐ x ∂μ, ∀ n, tsupport (approx p n) ⊆ U →
      (∫ q, approx p n q • f x q) = 0 := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases c : tsupport (approx p n) ⊆ U
    · exact (h _ (bump p n).contDiff_normed (bump p n).hasCompactSupport_normed c).mono
        (fun _ r _ => r)
    · exact ae_of_all μ fun _ v => (c v).elim
  obtain ⟨δ,t,k⟩ := Metric.mem_nhds_iff.mp u
  have L : Tendsto (fun n => (bump p n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [a,s] with x v w
  refine identify p w ((L.eventually (gt_mem_nhds t)).mono fun n r => v n ?_)
  rw [approx,ContDiffBump.tsupport_normed_eq]
  exact (Metric.closedBall_subset_ball r).trans k

end
end TargetContactJets

#print axioms TargetContactJets.identify
#print axioms TargetContactJets.Tested
#print axioms TargetContactJets.identify_ae
