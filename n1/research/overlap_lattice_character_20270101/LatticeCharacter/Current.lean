import LatticeCharacter.LiftSign
import LatticeCharacter.ColourOdd
import LatticeCharacter.Mirror

/-! A rotation argument for the full vector-spinor representation, independent of any choice of the two clover coefficients. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
open LatticeDag.FieldNodes LatticeDag.NameList LatticeSymm GoT GoT.WardLib
namespace LatticeCharacter

theorem invert_current {n : Names} (t : QuarterCurrent n) (μ : Fin 4) (i : Fin 2) :
    liftAll (n.J μ i) = -n.J μ i := by
  obtain ⟨ν,rfl⟩ := (Equiv.addRight (1 : Fin 4)).surjective μ
  change liftAll (n.J (ν+1) i) = -n.J (ν+1) i
  have h₁ : (1 : Fin 4) ≠ 0 := by decide
  have h₂ : (3 : Fin 4) ≠ 2 := by decide
  obtain ⟨a,ha⟩ := exists_lift h₁
  obtain ⟨b,hb⟩ := exists_lift h₂
  let A := (a.1⁻¹).1 * (a.1⁻¹).1
  let B := (b.1⁻¹).1 * (b.1⁻¹).1
  have at₂ (j) : lquarter 1 0 (lquarter 1 0 (n.J (ν+1) j)) =
      plane 1 0 ν • ∑ k, A j k • n.J (ν+1) k := component_twice t h₁ ha ν j
  have bt₂ (j) : lquarter 3 2 (lquarter 3 2 (n.J (ν+1) j)) =
      plane 3 2 ν • ∑ k, B j k • n.J (ν+1) k := component_twice t h₂ hb ν j
  simp only [liftAll,Module.End.mul_apply,at₂,map_smul,map_sum,bt₂]
  have r : (∑ j, A i j • plane 3 2 ν • ∑ k, B j k • n.J (ν+1) k) =
      plane 3 2 ν • ∑ k, (A * B) i k • n.J (ν+1) k := by
    simp only [Finset.smul_sum,Matrix.mul_apply,Finset.sum_smul,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring
  rw [r,smul_smul,vector_sign,show A * B = 1 from spin_cancel ha hb]
  simp [Matrix.one_apply]

theorem current_phase {n : Names} (t : QuarterCurrent n) (μ : Fin 4) (i : Fin 2)
    (low : n.J μ i ∈ Label.dim 7) : lQuarter (n.J μ i) = -Complex.I • n.J μ i := by
  rw [low_odd low (odd_current t μ i),invert_current t,smul_neg,neg_smul]

end LatticeCharacter

#print axioms LatticeCharacter.invert_current
#print axioms LatticeCharacter.current_phase
