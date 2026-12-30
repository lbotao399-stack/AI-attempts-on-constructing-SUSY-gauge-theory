import FdEnergyClaim
import GoT.Lib.Deriv
import GoT.Lib.Point
import GoT.Proof.EnergyDense
import GoT.Proof.SymbolBound

/-!
# A first-order energy identity and monotonicity on smooth vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem gain (s : T.U.SpectrumIn forwardCone) (k : ℕ) (v : T.U.smooth) :
    ‖(T.U.energy k v : T.H)‖ ≤ ‖(T.U.energy (k+1) v : T.H)‖ := by
  have p := (Proof.EnergyDense Proof.SymbolBound T.H T.U s).2.1 (T.U.energy k v)
  rw [Point.energy_succ]
  simpa only [add_zero,one_mul] using
    Point.gain T.U (E := 0) (T.U.energy k v) (by rwa [zero_mul])

theorem iterate (k : ℕ) (v : T.U.smooth) :
    T.U.energy (k+1) v = T.U.energy k (T.U.energy 1 v) := by
  simp only [PoincareRep.energy,pow_succ,pow_zero,Module.End.mul_apply,Module.End.one_apply]

theorem time_commute (c : Commutator T) (V : T.L) (f : Test) (v : T.U.smooth) :
    T.U.energy 1 (T.field V f v) = T.field V f (T.U.energy 1 v) +
      Complex.I • T.field V (dt 0 f) v := by
  have e := LinearMap.congr_fun (c (EuclideanSpace.single 0 1) V f) v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply] at e
  change T.U.gen _ _ - _ = -T.field V (dt 0 f) v at e
  simp only [PoincareRep.energy,pow_one,LinearMap.add_apply,Module.End.one_apply,
    PoincareRep.P,if_true,LinearMap.smul_apply,map_add,map_smul]
  rw [sub_eq_iff_eq_add.mp e,smul_add,smul_neg,neg_smul,neg_neg]
  abel

theorem step (c : Commutator T) (k : ℕ) (V : T.L) (f : Test) (v : T.U.smooth) :
    ‖(T.U.energy (k+1) (T.field V f v) : T.H)‖ ≤
      ‖(T.U.energy k (T.field V f (T.U.energy 1 v)) : T.H)‖ +
      ‖(T.U.energy k (T.field V (dt 0 f) v) : T.H)‖ := by
  rw [iterate,time_commute c,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul]

#print axioms FieldReconstruction.gain
#print axioms FieldReconstruction.iterate
#print axioms FieldReconstruction.time_commute
#print axioms FieldReconstruction.step
end FieldReconstruction
