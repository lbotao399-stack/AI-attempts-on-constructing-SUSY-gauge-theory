import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact squared residual polarization for the physical uncut
M/N metric and stationary energy. The actual source substitutions
are supplied separately, not asserted by this finite core. -/
noncomputable section
open scoped BigOperators
namespace ActualRemoteForwardEnergyCoreJan02
variable {F C K:Type} [Fintype F] [Fintype C] [Fintype K]

theorem zero_forward_residual
    (E M : F→ℝ) (V : C→ℝ) (N : K→ℝ)
    (hEnergy : (∑i,E i^2)=∑j,V j^2)
    (hTransfer : (∑i,E i*M i)=∑j,V j^2)
    (hGram : (∑i,M i^2)+(∑k,N k^2)=∑j,V j^2) :
    (∀i,E i=M i) ∧ (∀k,N k=0) := by
  classical
  have hExpand : (∑i,(E i-M i)^2) =
      (∑i,E i^2)-2*(∑i,E i*M i)+(∑i,M i^2) := by
    calc
      _ = ∑i, (E i^2-2*(E i*M i)+M i^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have hSum : (∑i,(E i-M i)^2)+(∑k,N k^2)=0 := by
    rw [hExpand]
    linarith
  have hS : 0≤∑i,(E i-M i)^2 := Finset.sum_nonneg fun i hi=>sq_nonneg _
  have hN : 0≤∑k,N k^2 := Finset.sum_nonneg fun k hk=>sq_nonneg _
  constructor
  · intro i
    have hi : (E i-M i)^2≤∑j,(E j-M j)^2 :=
      Finset.single_le_sum (fun j hj=>sq_nonneg (E j-M j)) (Finset.mem_univ i)
    have hz : (E i-M i)^2=0 := by nlinarith [sq_nonneg (E i-M i)]
    nlinarith
  · intro k
    have hk : N k^2≤∑j,N j^2 :=
      Finset.single_le_sum (fun j hj=>sq_nonneg (N j)) (Finset.mem_univ k)
    have hz : N k^2=0 := by nlinarith [sq_nonneg (N k)]
    nlinarith

end ActualRemoteForwardEnergyCoreJan02
#print axioms ActualRemoteForwardEnergyCoreJan02.zero_forward_residual
