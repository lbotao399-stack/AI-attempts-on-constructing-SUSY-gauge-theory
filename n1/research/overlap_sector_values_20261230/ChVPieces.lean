import ChVPoints
import ChVSpectral

/-!
# Parity components preserve the chiral kernel even without faithful labels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

def Balanced (T : Theory) (V : T.L) (f : Test) : Prop :=
  ∀ a (v : T.U.smooth), T.Qb a (T.field V f v) = T.field (T.par V) f (T.Qb a v)

theorem balance_piece (g : Graded T) (d : ChargeLift.Data T) (b : EnergyBound T)
    (r : Spin T) {V : T.L} (c : Chiral T V) (h : Test) (o : Bool) :
    Balanced T (piece T o V) h := by
  intro a u
  have m : T.Qb a (T.field V h u) = T.field (T.par V) h (T.Qb a u) :=
    DFunLike.congr_fun (commute d b c h a) u
  have k : T.Qb a (T.field (T.par V) h u) = T.field V h (T.Qb a u) :=
    DFunLike.congr_fun (exchange g d b r c h a).symm u
  cases o <;>
    simp only [piece,Bool.false_eq_true,↓reduceIte,map_smul,map_add,map_neg,par_par,
      LinearMap.smul_apply,LinearMap.add_apply,LinearMap.neg_apply,m,k]

theorem balance_neg {V : T.L} {h : Test} (e : Balanced T V h) : Balanced T (-V) h := by
  intro a u
  simp only [map_neg,LinearMap.neg_apply,e a]

theorem admissible_piece (g : Graded T) (d : ChargeLift.Data T) (b : EnergyBound T)
    (r : Spin T) {V : T.L} (c : Chiral T V) (h : Test) (o : Bool) :
    Admissible T (piece T o V) h := by
  have f := balance_piece g d b r c h o
  have e : Balanced T (T.par (piece T o V)) h := by
    cases o
    · rw [show T.par (piece T false V) = piece T false V from even_part T V]
      exact f
    · rw [show T.par (piece T true V) = -piece T true V from odd_part T V]
      exact balance_neg f
  constructor
  · intro a
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_apply,Module.End.mul_apply,e a,par_par]
  · intro u k a
    rw [f a,k,map_zero]

#print axioms ChiralValues.Balanced
#print axioms ChiralValues.balance_piece
#print axioms ChiralValues.balance_neg
#print axioms ChiralValues.admissible_piece
end ChiralValues
