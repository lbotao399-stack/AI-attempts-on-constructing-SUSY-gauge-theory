import LatticeSymm.Odd
import Recon.Compose.QuarterSpin

/-! The spin matrices cancel for the two planes. Every vector direction changes sign exactly once. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
open LatticeDag.FieldNodes LatticeDag.NameList LatticeSymm GoT GoT.WardLib
namespace LatticeCharacter

theorem spin_cancel {a b : SL2 × SL2} (ha : IsLift 1 0 a) (hb : IsLift 3 2 b) :
    ((a.1⁻¹).1 * (a.1⁻¹).1) * ((b.1⁻¹).1 * (b.1⁻¹).1) = 1 := by
  have e : a.1 * b.1 = 1 := by
    rw [lift_a hb,lift_b ha]
    exact (Sl2.dg_mul _ _).symm.trans (by rw [mul_inv_cancel,Sl2.dg_one])
  have h : a.1⁻¹ = b.1 := (inv_eq_of_mul_eq_one_right e)
  rw [h,← Matrix.SpecialLinearGroup.coe_mul,← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul,mul_assoc,← mul_assoc b.1 b.1⁻¹,
    mul_inv_cancel,one_mul,mul_inv_cancel]
  rfl

def plane (i j ν : Fin 4) : ℂ := (dirSign j ν : ℂ) * dirSign j (Equiv.swap i j ν)

theorem vector_sign (ν : Fin 4) : plane 1 0 ν * plane 3 2 ν = -1 := by
  fin_cases ν <;> simp +decide [plane,dirSign,Equiv.swap_apply_def]

end LatticeCharacter

#print axioms LatticeCharacter.spin_cancel
#print axioms LatticeCharacter.vector_sign
