import XuGap.BoostAxes
import XuGap.SpatialJoint

/-!
# Transporting the energy band and the strictly timelike region
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type*} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} (R : Spatial ≃ₗᵢ[ℝ] Spatial)

def LorentzAction.Adapted (A : LorentzAction S L) (g : L) (E : ℝ)
    (R : Spatial ≃ₗᵢ[ℝ] Spatial) : Prop :=
  ∀ p, A.momentum g p = forwardBoost E (spatialAxes R (jointVector p))

theorem LorentzAction.adapted_exists (A : LorentzAction S L)
    (hR : R.toLinearEquiv.det = 1) (he : 0 < E) :
    ∃ g, A.Adapted g E R := by
  obtain ⟨b,hb⟩ := A.boost pole pole_norm E he
  obtain ⟨a,ha⟩ := A.rotation R hR
  refine ⟨b*a,fun p => ?_⟩
  rw [A.productMomentum,ha,hb,spatialAxes_joint,forward_rapidity]

variable {R} {g : L} (h : A.Adapted g E R)

include h in
theorem LorentzAction.Adapted.energy (he : 0 < E) (hu : E ≤ 1)
    (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (hb : p.1 ≤ E) : (A.momentum g p).1 ≤ 1 := by
  rw [h p,spatialAxes_joint]
  have ha := (spatial_abs (R p.2) 2).trans ((R.norm_map _).le.trans hp)
  exact (boost_band he hu (p := jointVector (spatialTurn R p)) ha hb).2

include h in
theorem LorentzAction.Adapted.bounded (he : 0 < E) (hu : E ≤ 1) (v : H) :
    S.cut 1 ((A.motion g).W (S.cut E v)) = (A.motion g).W (S.cut E v) := by
  have hf : BoundedSymbol (energySymbol 1 ∘ A.momentum g) :=
    ⟨(energySymbol_bounded 1).1.comp (A.motion g).continuous.measurable,
      1,fun _ => energySymbol_unit _ _⟩
  rw [JointSpectrum.cut,(A.motion g).implement _ (energySymbol_bounded 1),
    JointSpectrum.cut,← ContinuousLinearMap.mul_apply,← S.mul hf (energySymbol_bounded E)]
  have hz : S.read (fun p => (energySymbol 1 ∘ A.momentum g) p * energySymbol E p) =
      S.read (energySymbol E) := by
    apply S.congr (hf.product (energySymbol_bounded _)) (energySymbol_bounded _)
    intro p hp
    by_cases hq : p.1 ≤ E
    · simp [energySymbol,hq,h.energy he hu p hp hq]
    simp [energySymbol,hq]
  rw [hz]

include h in
theorem LorentzAction.Adapted.interior (he : 0 < E) (p : FourMomentum) :
    A.momentum g p ∈ boostedInterior E ↔ jointVector p ∈ timelikeCut E := by
  rw [h p,← spatialAxes_interior R]
  have hi : Function.Injective (forwardBoost E) :=
    Function.LeftInverse.injective (backward_forward he)
  exact hi.mem_set_image

include h in
theorem LorentzAction.Adapted.project (he : 0 < E) (x : H) :
    (S.spatialAt 1).P (boostedInterior E) ((A.motion g).W x) =
      (A.motion g).W (S.interiorCut E x) := by
  change S.read (spectralEvent ((fun p : FourMomentum => (1:ℝ) • p) ⁻¹' boostedInterior E))
    ((A.motion g).W x) = _
  simp only [one_smul]
  change S.read (spectralEvent (boostedInterior E)) ((A.motion g).W x) = _
  rw [(A.motion g).implement _ (spectralEvent_bounded (boostedInterior_measurable he))]
  have hp : spectralEvent (boostedInterior E) ∘ A.momentum g = interiorIndicator E := by
    funext p
    by_cases hz : jointVector p ∈ timelikeCut E <;>
      simp [spectralEvent,indicator,h.interior he,interiorIndicator,hz]
  rw [hp]
  rfl

#print axioms XuGap.LorentzAction.adapted_exists
#print axioms XuGap.LorentzAction.Adapted.energy
#print axioms XuGap.LorentzAction.Adapted.bounded
#print axioms XuGap.LorentzAction.Adapted.interior
#print axioms XuGap.LorentzAction.Adapted.project

end XuGap
