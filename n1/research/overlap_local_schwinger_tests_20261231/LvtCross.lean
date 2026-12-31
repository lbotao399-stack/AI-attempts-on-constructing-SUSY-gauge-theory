import LvtClaim
import VfpEnd

/-!
# Use a balanced difference of two compact tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}

def tests (O : Set E4) (w : Window) (F : E4 → ℂ) : Prop :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∀ f : Probe w, tsupport f.f ⊆ O → (∫ x, f.f x * F x) = 0

theorem cross {F : E4 → ℂ} (c : Continuous F) (h : tests O w F) (b : O ⊆ inside w)
    {f g : Test} (cf : HasCompactSupport f) (sf : tsupport f ⊆ O)
    (cg : HasCompactSupport g) (sg : tsupport g ⊆ O) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ y, g y) * (∫ x, f x * F x) = (∫ x, f x) * (∫ y, g y * F y) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  let l := (∫ y, g y)
  let r := (∫ x, f x)
  let p : Test := l • f - r • g
  obtain ⟨cp,sp⟩ := adjustment cf cg (sf.trans b) (sg.trans b) l r
  have mp : (∫ z, p z) = 0 := by
    have e := map_sub (SchwartzMap.integralCLM ℂ (volume : Measure E4) (V := ℂ))
      (l • f) (r • g)
    rw [map_smul,map_smul] at e
    exact e.trans (sub_eq_zero.mpr (mul_comm l r))
  have sub : tsupport p ⊆ O := by
    refine Subset.trans ?_ (union_subset sf sg)
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra a
    rw [mem_union,not_or] at a
    exact hx (by simp [p,image_eq_zero_of_nmem_tsupport a.1,image_eq_zero_of_nmem_tsupport a.2])
  have z : (∫ x, p x * F x) = 0 := h ⟨p,cp,mp,sp⟩ sub
  have lf := (f.continuous.mul c).integrable_of_hasCompactSupport (μ := volume) cf.mul_right
  have lg := (g.continuous.mul c).integrable_of_hasCompactSupport (μ := volume) cg.mul_right
  simp only [p,SchwartzMap.sub_apply,SchwartzMap.smul_apply,smul_eq_mul,sub_mul,
    mul_assoc,integral_sub (lf.const_mul l) (lg.const_mul r),integral_const_mul] at z
  exact sub_eq_zero.mp z

#print axioms LocalVacuumTests.tests
#print axioms LocalVacuumTests.cross
end LocalVacuumTests
