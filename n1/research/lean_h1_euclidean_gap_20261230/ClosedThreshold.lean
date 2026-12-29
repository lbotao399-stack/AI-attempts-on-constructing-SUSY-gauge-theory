import ExactStep
import WordEdge
import NoEnergyAtom

/-!
# The rate endpoint for the covered Lorentz action

A lower invariant mass bound allows a massive shell in the joint
spectrum. A fixed positive energy slice has zero vector measure.
-/
noncomputable section
open Filter Topology Set MeasureTheory TopologicalSpace
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L] [SeparableSpace L]
    (A : LorentzAction S L)

include A in
theorem LorentzAction.energy_level_null {e : ℝ} (he : 0 < e) (x : H) :
    S.μ x {p | p.1 = e} = 0 := by
  have eq : spectralEvent {p | p.1 = e} = edgeLevel e := by
    funext p
    by_cases hp : p.1 = e <;> simp [spectralEvent, edgeLevel, hp]
  rw [S.event (measurableSet_eq_fun measurable_fst measurable_const) x, eq,
    A.no_positive_energy he]
  simp

include A in
theorem LorentzAction.flat_at_mass {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) :
    S.cut e = S.cut 0 := by
  exact sub_eq_zero.mp ((S.edgeLevel_eq he mass).symm.trans (A.no_positive_energy he))

include A in
theorem LorentzAction.strong_at_mass {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) (x : H) :
    Tendsto (fun n : ℕ => (((Real.exp e : ℂ) • (S.buffer - S.cut 0)) ^ n) x)
      atTop (𝓝 0) := by
  simpa only [A.flat_at_mass he mass, sub_self, ContinuousLinearMap.zero_apply] using
    S.edge_limit he mass x

variable [CompleteSpace H] (Z : ContinuumSector S L ι)

theorem ContinuumSector.word_iff_flat {e : ℝ} (he : 0 < e) :
    Z.wordDecay e ↔ S.cut e = S.cut 0 := by
  refine ⟨fun h => Z.action.flat_at_mass he ((Z.word_iff_mass he).mp h), fun h => ?_⟩
  exact Z.word_read.mpr (S.denseRead_of_flat h _)

theorem ContinuumSector.word_iff_limit {e : ℝ} (he : 0 < e) :
    Z.wordDecay e ↔ ∀ l : List (Z.fields.fields univ),
      Tendsto (Z.wordEdge e l) atTop (𝓝 0) := by
  constructor
  · intro h l
    simpa only [(Z.word_iff_flat he).mp h, sub_self, ContinuousLinearMap.zero_apply,
      norm_zero, zero_pow (by decide : 2 ≠ (0 : ℕ))] using (Z.wordEdge_limit he h l).1
  · intro h
    rw [Z.word_iff_flat he, Z.closed_edge_iff he]
    exact fun l _ hε => ((h l).eventually (gt_mem_nhds hε)).exists

include Z in
theorem ContinuumSector.step_iff_closed {e : ℝ} (he : 0 < e) :
    ‖S.buffer - S.cut 0‖ ≤ Real.exp (-e) ↔ S.cut e = S.cut 0 :=
  (Z.word_iff_step he).symm.trans (Z.word_iff_flat he)

#print axioms XuGap.LorentzAction.energy_level_null
#print axioms XuGap.LorentzAction.flat_at_mass
#print axioms XuGap.LorentzAction.strong_at_mass
#print axioms XuGap.ContinuumSector.word_iff_flat
#print axioms XuGap.ContinuumSector.word_iff_limit
#print axioms XuGap.ContinuumSector.step_iff_closed
end XuGap
