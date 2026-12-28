import XuGap.BoostRegion
import XuGap.InteriorBands

/-!
# The mixed boost orbit from the actual four translation waves
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type*} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} (R : Spatial ≃ₗᵢ[ℝ] Spatial)

variable {R} {g : L} (h : A.Adapted g E R)

def LorentzAction.unshift (A : LorentzAction S L) (g : L) (y : Spatial) :=
  (A.position g).symm (spaceVector y)

theorem LorentzAction.unshift_zero (A : LorentzAction S L) (g : L) :
    A.unshift g 0 = 0 := by simp [LorentzAction.unshift]

theorem LorentzAction.place (A : LorentzAction S L) (g : L) (y : Spatial) :
    A.position g (A.unshift g y) = spaceVector y :=
  LinearEquiv.apply_symm_apply _ _

theorem space_split (x : Spatial) : splitPosition (spaceVector x) = (0,x) := rfl

include h in
theorem LorentzAction.Adapted.phase (k x : Momentum) (y : Spatial) :
    offsetPhase k x * spatialPhase (boostSpace E (spatialAxes R k)) y =
      offsetPhase k (x + A.unshift g y) := by
  have hd := A.dual g (A.unshift g y) (splitPosition k)
  rw [A.place,space_split,h (splitPosition k),jointVector_split] at hd
  have hh := scaled_phase 1 (splitPosition k) (A.unshift g y)
  rw [one_smul,one_smul,jointVector_split] at hh
  have ha : spatialPhase (boostSpace E (spatialAxes R k)) y =
      offsetPhase k (A.unshift g y) := by
    rw [hh,← hd]
    simp only [translationWave,forwardBoost,timePhase,spatialPhase,zero_mul,zero_add,mul_one]
  rw [ha,offsetPhase,offsetPhase,offsetPhase,inner_add_left,Complex.ofReal_add,add_mul,
    Complex.exp_add]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Momentum → Y}

def LorentzAction.Adapted.orbit (h : A.Adapted g E R) (w : TransferBand E D) :
    BoostOrbit E (fun x y => D (x + A.unshift g y)) where
  axes := spatialAxes R
  time := spatialAxes_time R
  waves := w.waves
  bound := w.M
  bounded n x y := by
    simp_rw [h.phase]
    exact w.bounded _ _
  limit x y := by
    simp_rw [h.phase]
    exact w.limit _

include h in
theorem LorentzAction.Adapted.wave {D : H →L[ℂ] H} (he : 0 < E) :
    Nonempty (BoostOrbit E (fun x y => S.fullShift E (x+A.unshift g y) D)) := by
  obtain ⟨w,_⟩ := S.shiftTransfer he.le D
  exact ⟨h.orbit w⟩

#print axioms XuGap.LorentzAction.unshift_zero
#print axioms XuGap.LorentzAction.place
#print axioms XuGap.space_split
#print axioms XuGap.LorentzAction.Adapted.phase
#print axioms XuGap.LorentzAction.Adapted.wave

end XuGap
