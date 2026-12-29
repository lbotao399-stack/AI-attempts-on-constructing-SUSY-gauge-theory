import EnergyDensity

/-!
# A universally null energy set is null on almost all boost rays
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem pull_null (A : LorentzAction S L) {s : Set FourMomentum}
    (hs : MeasurableSet s) (z : ∀ x : H, S.μ x s = 0) (g : L) (x : H) :
    S.μ x (A.momentum g ⁻¹' s) = 0 := by
  rw [S.event_zero (hs.preimage (A.motion g).continuous.measurable)]
  have e : spectralEvent (A.momentum g ⁻¹' s) = spectralEvent s ∘ A.momentum g := by
    funext p
    by_cases hp : A.momentum g p ∈ s <;> simp [spectralEvent, hp]
  rw [e]
  apply (A.motion g).W.injective
  rw [← (A.motion g).implement _ (spectralEvent_bounded hs), map_zero]
  exact (S.event_zero hs _).mp (z _)

theorem ray_sections (A : LorentzAction S L) {s : Set ℝ} (hs : MeasurableSet s)
    (z : ∀ x : H, S.μ x (Prod.fst ⁻¹' s) = 0) (n : Spatial) (hn : ‖n‖ = 1) (x : H) :
    ∀ᵐ p ∂S.μ x, volume {u : ℝ | 0 < u ∧ (rapidityMap n u p).1 ∈ s} = 0 := by
  letI := S.finite x
  let P (p : FourMomentum) (u : ℝ) := ¬ (0 < u ∧ (rapidityMap n u p).1 ∈ s)
  have mp : MeasurableSet {z : FourMomentum × ℝ | P z.1 z.2} :=
    ((measurableSet_Ioi.preimage measurable_snd).inter (hs.preimage (measurable_boost_energy n))).compl
  have all : ∀ᵐ u : ℝ, ∀ᵐ p ∂S.μ x, P p u := by
    apply Filter.Eventually.of_forall
    intro u
    by_cases hu : 0 < u
    · obtain ⟨g,hg⟩ := A.boost n hn u hu
      have t := pull_null A (hs.preimage measurable_fst) z g x
      rw [hg] at t
      rw [ae_iff]
      simpa only [P,hu,true_and,not_not] using t
    · exact .of_forall fun _ h => hu h.1
  filter_upwards [(Measure.ae_ae_comm mp).mpr all] with p hp
  rw [ae_iff] at hp
  simpa only [P,not_not] using hp

#print axioms GoT.Energy.pull_null
#print axioms GoT.Energy.ray_sections
end GoT.Energy
