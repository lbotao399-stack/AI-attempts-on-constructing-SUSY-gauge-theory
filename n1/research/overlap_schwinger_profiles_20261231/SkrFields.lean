import SkrScale
import RowEnd
import PmvLeft
import PegEnd

/-!
# The integral against a fixed vector in the smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window} {f : Probe w} {g : Test}
variable {T : Theory}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

def fieldMap (b : Fields T) (V : T.L) (u : T.U.smooth) : Test →L[ℂ] T.H where
  toFun h := T.field V h u
  map_add' h k := by simp
  map_smul' c h := by simp
  cont := by simpa [PoincareRep.energy] using field_cont b V 0 u

def atom (κ : ℝ → Test) (r : ℝ) (w : Window) (V : T.L) (u : T.U.smooth) (x : E4) : T.H :=
  fourth r • (T.field V (PointProfiles.shift (r • space x) (κ (r * clock w x))) u : T.H)

def Average {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : Test) (U : E4 → H) (v : H) : Prop :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∀ a : H, ⟪a,v⟫_ℂ = ∫ x, f x * ⟪a,U x⟫_ℂ

theorem left_average {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : Test} {U : E4 → H} {v : H} (h : Average f U v) (a : H) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ⟪v,a⟫_ℂ = ∫ x, conj (f x) * ⟪U x,a⟫_ℂ := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  rw [← inner_conj_symm,h a]
  refine @conjugate_integral E4 _ _ _ _ (fun x => ?_)
  rw [map_mul,inner_conj_symm]

theorem field_average (b : Fields T) (sp : T.U.SpectrumIn forwardCone) (hk : IsHeat κ)
    (h : Lift κ f g) (hr : 0 < r) (V : T.L) {u : T.U.smooth} (hu : Fixed T u) :
    Average f.f (atom κ r w V u) (T.field V (PointProfiles.dilate r g) u : T.H) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  intro a
  have e := scaled h hr ((innerSL ℂ a).comp (fieldMap b V u))
  change ⟪a,(T.field V (PointProfiles.dilate r g) u : T.H)⟫_ℂ =
    ∫ x, f.f x * ⟪a,(T.field V (sample κ r (clock w x) (space x)) u : T.H)⟫_ℂ at e
  simp only [sample_field (PointProfiles.core b sp) hk V hu hr (clock_pos w _)] at e
  exact e

#print axioms SmoothProfiles.fieldMap
#print axioms SmoothProfiles.atom
#print axioms SmoothProfiles.Average
#print axioms SmoothProfiles.left_average
#print axioms SmoothProfiles.field_average
end SmoothProfiles
