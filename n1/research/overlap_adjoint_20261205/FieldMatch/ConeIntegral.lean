import ConeSlice

/-! # Weighted integrability up to the spacelike endpoint -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric
open scoped ENNReal

variable {w u : Momentum} {s : ℝ}

def cone_mass (w : Momentum) (r : Momentum → ℝ) (u : Momentum) :=
  ∫ s, ‖cone_weight w r (s,u)‖ ∂cone_interval

theorem cone_integral (hw : ‖w‖ = 1) {r : Momentum → ℝ}
    (h : Integrable r direction_law) (a : ∀ᵐ u ∂direction_law, 0 ≤ r u) :
    (∀ᵐ u ∂cone_law, Integrable (fun s => cone_weight w r (s,u)) cone_interval) ∧
    Integrable (cone_mass w r) cone_law ∧
    (∫ u, cone_mass w r u ∂cone_law) ≤ ∫ u, r u ∂direction_law := by
  letI := cone_prob
  have hm : AEStronglyMeasurable (cone_weight w r) (cone_interval.prod cone_law) := by
    have h₁ := h.aestronglyMeasurable.comp_quasiMeasurePreserving (cone_quasi hw)
    exact (measurable_fst.pow_const 4).aestronglyMeasurable.mul h₁
  have sb : ∀ᵐ s ∂cone_interval, Integrable (fun u => cone_weight w r (s,u)) cone_law ∧
      (∫ u, ‖cone_weight w r (s,u)‖ ∂cone_law) ≤ ∫ u, r u ∂direction_law := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact cone_slice hw hs h a
  have b : Integrable (fun s => ∫ u, ‖cone_weight w r (s,u)‖ ∂cone_law) cone_interval := by
    apply (integrable_const (∫ u, r u ∂direction_law)).mono' hm.norm.integral_prod_right'
    filter_upwards [sb] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hs.2
  have k := (integrable_prod_iff hm).mpr ⟨sb.mono fun _ hs => hs.1,b⟩
  obtain ⟨u,v⟩ := (integrable_prod_iff' hm).mp k
  refine ⟨u,v,?_⟩
  unfold cone_mass
  rw [← integral_prod_symm _ k.norm,integral_prod _ k.norm]
  refine (integral_mono_ae b (integrable_const (∫ u, r u ∂direction_law))
    (sb.mono fun _ hs => hs.2)).trans_eq ?_
  simp [integral_const,measureReal_def,cone_interval,Real.volume_Ioc]

#print axioms XuGap.EnergyUnits.cone_integral

end EnergyUnits
end XuGap
