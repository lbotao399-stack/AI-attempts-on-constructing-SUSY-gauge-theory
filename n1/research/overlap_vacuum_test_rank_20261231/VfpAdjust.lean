import VfpClaim
import Recon.Proof.FormAtWords

/-!
# Subtract a compact test of matching mass without changing the window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}

theorem adjustment {f g : Test} (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (sf : tsupport f ⊆ inside w) (sg : tsupport g ⊆ inside w) (a b : ℂ) :
    HasCompactSupport ⇑(a • f - b • g : Test) ∧
    ∀ x ∈ tsupport (a • f - b • g : Test), w.lo ≤ x 0 ∧ x 0 ≤ w.hi := by
  have s : tsupport (a • f - b • g : Test) ⊆ tsupport f ∪ tsupport g := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h
    rw [mem_union,not_or] at h
    apply hx
    rw [SchwartzMap.sub_apply,SchwartzMap.smul_apply,SchwartzMap.smul_apply,
      image_eq_zero_of_nmem_tsupport h.1,image_eq_zero_of_nmem_tsupport h.2,smul_zero,
      smul_zero,sub_zero]
  refine ⟨(cf.union cg).of_isClosed_subset (isClosed_tsupport _) s,fun x hx => ?_⟩
  have e := union_subset sf sg (s hx)
  exact ⟨e.1.le,e.2.le⟩

theorem open_inside (w : Window) : IsOpen (inside w) :=
  (isOpen_lt (continuous_const (y := w.lo)) (show Continuous fun x : E4 => x 0 by fun_prop)).inter
    (isOpen_lt (show Continuous fun x : E4 => x 0 by fun_prop) (continuous_const (y := w.hi)))

theorem has_mass (hx : x ∈ inside w) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∃ f : Test, HasCompactSupport f ∧ tsupport f ⊆ inside w ∧ (∫ y, f y) ≠ 0 := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  classical
  have ho := open_inside w
  by_contra! h
  have e := Recon.open_unique ho (v := fun _ => 1) continuousOn_const
    (fun f cf sf => by simpa using h f cf sf) x hx
  exact one_ne_zero e

#print axioms VacuumTestsFree.adjustment
#print axioms VacuumTestsFree.open_inside
#print axioms VacuumTestsFree.has_mass
end VacuumTestsFree
