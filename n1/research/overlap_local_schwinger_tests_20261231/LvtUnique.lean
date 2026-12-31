import LvtCross

/-!
# Apply distributional uniqueness once in each variable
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

theorem unweight {F : E4 → ℂ} (c : Continuous F) (a b : ℂ) (op : IsOpen O)
    (h : letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
         ∀ f : Test, HasCompactSupport f → tsupport f ⊆ O →
           a * (∫ x, f x * F x) = (∫ x, f x) * b) (hx : x ∈ O) :
    a * F x = b := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  refine sub_eq_zero.mp (Recon.open_unique op
    (v := fun x => a * F x - b) ((continuous_const.mul c).sub continuous_const).continuousOn
      (fun f cf sf => ?_) x hx)
  have e : (fun x => f x * (a * F x - b)) = fun x => a * (f x * F x) - f x * b := by
    funext y
    ring
  have l : Integrable (fun x => f x * F x) :=
    (f.continuous.mul c).integrable_of_hasCompactSupport cf.mul_right
  rw [e,integral_sub (l.const_mul a) ((f.continuous.integrable_of_hasCompactSupport cf).mul_const b),
    integral_const_mul,integral_mul_const,h f cf sf,sub_self]

theorem both {F : E4 → ℂ} (c : Continuous F) (h : tests O w F)
    (op : IsOpen O) (b : O ⊆ inside w) (hx : x ∈ O) (hy : y ∈ O) : F x = F y := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  have e : 1 * F x = F y := by
    refine unweight c 1 _ op (fun f cf sf => ?_) hx
    rw [one_mul]
    exact (unweight c (∫ z, f z) (∫ z, f z * F z) op
      (fun g cg sg => cross c h b cg sg cf sf) hy).symm
  simpa using e

#print axioms LocalVacuumTests.unweight
#print axioms LocalVacuumTests.both
end LocalVacuumTests
