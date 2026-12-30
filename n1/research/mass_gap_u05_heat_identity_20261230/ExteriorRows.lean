import PairedWords.WickOrder
import XuGap.PairedFrame

/-! The product of a finite array of anticommuting letters in the fixed donor orientation. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def Anti (x : Fin N → A) : Prop := ∀ i j, x i * x j + x j * x i = 0

def compose (x : Fin N → A) : Row N →ₗ[ℂ] A where
  toFun v := ∑ i, v i • x i
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum,smul_smul]

theorem at_basis (x : Fin N → A) (i : Fin N) : compose x (basisRow i) = x i := by
  simp [compose,basisRow,ite_smul]

theorem Anti.nilpotent {x : Fin N → A} (h : Anti x) (v : Row N) :
    compose x v * compose x v = 0 := by
  suffices h2 : (2:ℂ) • (compose x v * compose x v) = 0 from
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [two_smul]
  change (∑ i, v i • x i) * (∑ i, v i • x i) +
    (∑ i, v i • x i) * (∑ i, v i • x i) = 0
  conv_lhs =>
    lhs
    rw [Finset.sum_mul]
  conv_lhs =>
    rhs
    rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,← smul_add,← smul_add,h]
  simp

def chain (x : Fin N → A) (w : Fin k → Fin N) : A := (List.ofFn fun i => x (w i)).prod

theorem exterior_chain {x : Fin N → A} (h : Anti x) (w : Fin k → Fin N) :
    ExteriorAlgebra.lift ℂ ⟨compose x, h.nilpotent⟩
      (ExteriorAlgebra.ιMulti ℂ k (basisRow ∘ w)) = chain x w := by
  rw [ExteriorAlgebra.ιMulti_apply,map_list_prod,List.map_ofFn]
  simp [Function.comp_def,ExteriorAlgebra.lift_ι_apply,at_basis,chain]

#print axioms ThermalWords.Anti
#print axioms ThermalWords.compose
#print axioms ThermalWords.at_basis
#print axioms ThermalWords.Anti.nilpotent
#print axioms ThermalWords.chain
#print axioms ThermalWords.exterior_chain

end ThermalWords
end
