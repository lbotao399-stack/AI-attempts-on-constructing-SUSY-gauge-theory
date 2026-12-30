import FdSharpOrbit

/-!
# Real-time difference quotients converge in every energy graph
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

def velocity (T : Theory) (v : T.U.smooth) : T.U.smooth := Complex.I • T.U.P 0 v

def quotient (T : Theory) (v : T.U.smooth) (t : ℝ) : T.U.smooth :=
  ((t⁻¹ : ℝ) : ℂ) • (T.U.move (clock t) v - v)

theorem velocity_eq (v : T.U.smooth) :
    velocity T v = T.U.gen (EuclideanSpace.single 0 1) v := by
  simp only [velocity,PoincareRep.P,if_true,LinearMap.smul_apply,smul_smul,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem velocity_energy (k : ℕ) (v : T.U.smooth) :
    T.U.energy k (velocity T v) = velocity T (T.U.energy k v) := by
  have q : Commute (T.U.energy k) (T.U.P 0) :=
    ((Commute.one_left (T.U.P 0)).add_left (Commute.refl _)).pow_left k
  rw [velocity,velocity,map_smul,← Module.End.mul_apply,q.eq,Module.End.mul_apply]

theorem clock_zero : clock 0 = 0 := zero_smul _ _

theorem quotient_limit (v : T.U.smooth) (k : ℕ) :
    Tendsto (fun t => (T.U.energy k (quotient T v t) : T.H)) (𝓝[≠] 0)
      (𝓝 (T.U.energy k (velocity T v) : T.H)) := by
  have h : HasDerivAt (fun t => T.U.trans (clock t) (T.U.energy k v : T.H))
      (velocity T (T.U.energy k v) : T.H) 0 := by
    rw [velocity_eq]
    exact Deriv.orbit_deriv (T.U.energy k v) _
  rw [velocity_energy]
  have j := h.tendsto_slope_zero
  simp only [zero_add,clock_zero,Move.trans_zero] at j
  simp only [quotient,map_smul,map_sub,move_energy,Submodule.coe_smul_of_tower,
    Submodule.coe_sub]
  simp only [Complex.coe_smul]
  exact j

theorem clock_limit (v : T.U.smooth) (k : ℕ) :
    Tendsto (fun t => (T.U.energy k (T.U.move (clock t) v) : T.H)) (𝓝[≠] 0)
      (𝓝 (T.U.energy k v : T.H)) := by
  simp only [move_energy]
  have a := ((T.U.trans_continuous (T.U.energy k v)).comp clock_cont).tendsto 0
  rw [Function.comp_apply,clock_zero,Move.trans_zero] at a
  exact a.mono_left nhdsWithin_le_nhds

#print axioms FieldReconstruction.velocity
#print axioms FieldReconstruction.quotient
#print axioms FieldReconstruction.velocity_eq
#print axioms FieldReconstruction.velocity_energy
#print axioms FieldReconstruction.clock_zero
#print axioms FieldReconstruction.quotient_limit
#print axioms FieldReconstruction.clock_limit
end FieldReconstruction
