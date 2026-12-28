import XuGap.BoostField
import XuGap.RotationChoice

/-!
# Rotation of the point matrices on every finite energy band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (hr : X.action.momentum g = spatialTurn R) (e : GapScale) (f : TimeTest)

include hr in
theorem ContinuumSector.turn_read {b : FourMomentum → ℂ} (hb : BoundedSymbol b)
    (h : ∀ p, b (spatialTurn R p) = b p) (x : H) :
    S.read b ((X.action.motion g).W x) = (X.action.motion g).W (S.read b x) := by
  have he : b ∘ X.action.momentum g = b := by rw [hr]; exact funext h
  rw [(X.action.motion g).implement _ hb,he]

include hr in
theorem ContinuumSector.turn_input (E : ℝ) (x : H) :
    X.action.transform g ((S.input E).includeBand x) =
      (S.input E).includeBand ((X.action.motion g).W x) :=
  Subtype.ext (ContinuumSector.turn_read hr (energySymbol_bounded E) (fun _ => rfl) x).symm

include hr in
theorem ContinuumSector.turn_origin (E : ℝ) (i : ι) (v : H) :
    (X.action.motion g).W (originOp (X.fields.form i) E v) =
      ∑ k ∈ (X.mix g i).support, X.mix g i k •
        originOp (X.fields.form k) E ((X.action.motion g).W v) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨x,rfl⟩ := (X.action.motion g).W.surjective y
  rw [LinearIsometryEquiv.inner_map_map,originOp,physicalPoint_element,X.transform,map_zero,
    ContinuumSector.turn_input hr,ContinuumSector.turn_input hr,inner_sum]
  simp only [inner_smul_right,originOp,physicalPoint_element,Finsupp.sum]

include hr in
theorem ContinuumSector.turn_adjoint (E : ℝ) (i : ι) (v : H) :
    (X.action.motion g).W (originOp (X.fields.form (X.fields.conjugate i)) E v) =
      ∑ k ∈ (X.mix g i).support, conj (X.mix g i k) •
        originOp (X.fields.form (X.fields.conjugate k)) E ((X.action.motion g).W v) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨x,rfl⟩ := (X.action.motion g).W.surjective y
  rw [LinearIsometryEquiv.inner_map_map,originOp,physicalPoint_element,X.fields.adjoint,
    X.transform,map_zero,ContinuumSector.turn_input hr,ContinuumSector.turn_input hr,inner_sum]
  simp only [inner_smul_right,originOp,physicalPoint_element,X.fields.adjoint,Finsupp.sum,
    Complex.star_def,map_sum,map_mul]

include hr in
theorem ContinuumSector.turn_clock (m : ℕ) (t : ℝ) (v : H) :
    (scaledClock e m).group S t ((X.action.motion g).W v) =
      (X.action.motion g).W ((scaledClock e m).group S t v) :=
  ContinuumSector.turn_read hr ((scaledClock e m).phase_bounded t) (fun _ => rfl) v

include hr in
theorem ContinuumSector.turn_band (m : ℕ) (v : H) :
    (S.rescale e).resolution.band m ((X.action.motion g).W v) =
      (X.action.motion g).W ((S.rescale e).resolution.band m v) :=
  ContinuumSector.turn_read hr ((slice_bounded m).rescale e) (fun _ => rfl) v

#print axioms XuGap.ContinuumSector.turn_read
#print axioms XuGap.ContinuumSector.turn_input
#print axioms XuGap.ContinuumSector.turn_origin
#print axioms XuGap.ContinuumSector.turn_adjoint
#print axioms XuGap.ContinuumSector.turn_clock
#print axioms XuGap.ContinuumSector.turn_band

end XuGap
