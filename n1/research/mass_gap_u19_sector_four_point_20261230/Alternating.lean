import LatticeGap.Checks.Bilinear
import SectorFourth.Match

/-! The two spin orders differ by a sign in the actual space of classical labels. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix

theorem singlet_alternates (a b : Fin 4) : singlet a b + singlet b a = 0 := by
  apply Subtype.ext
  change classicalZero.mkQ (singletRaw a b) + classicalZero.mkQ (singletRaw b a) = 0
  rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [classicalZero, Submodule.mem_iInf]
  intro Φ
  rw [LinearMap.mem_ker]
  change Φ.value _ = 0
  simp only [singletRaw,map_add,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Smooth.value,map_mul,FreeAlgebra.lift_ι_apply,Smooth.factor]
  exact ExteriorAlgebra.ι_add_mul_swap _ _

def sourceMass (p : Bool) : Label :=
  if p then -singlet 0 1 else singlet 2 3

theorem mass_dimension (p : Bool) : sourceMass p ∈ Label.dim 6 := by
  cases p
  · exact singlet_mem 2 3
  · exact Submodule.neg_mem _ (singlet_mem 0 1)

theorem mass_from_pair (p : Bool) : sourceMass p = (if p then (-1:ℂ) else 1) •
    singlet (spin p false) (spin p true) := by
  cases p <;> simp [sourceMass,spin]

#print axioms SectorFourth.singlet_alternates
#print axioms SectorFourth.sourceMass
#print axioms SectorFourth.mass_dimension
#print axioms SectorFourth.mass_from_pair

end SectorFourth
end
