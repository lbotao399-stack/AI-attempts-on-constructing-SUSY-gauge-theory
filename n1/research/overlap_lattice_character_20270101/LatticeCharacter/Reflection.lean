import LatticeCharacter.Labels

/-! Antilinear order reversal exchanges chiralities and conjugates the character, on each lattice axis. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
namespace LatticeCharacter

theorem reflect_phase (μ i j : Fin 4) :
    (chargeSpin * gammaSpin μ) i j * spinPhase j =
      (starRingEnd ℂ) (spinPhase i) * (chargeSpin * gammaSpin μ) i j := by
  have d : ∀ μ i j, spinTable μ i j ≠ 0 → ¬(i.val < 2 ↔ j.val < 2) := by decide
  rw [spin_table]
  by_cases h : spinTable μ i j = 0
  · rw [h,map_zero,zero_mul,mul_zero]
  have e := d μ i j h
  unfold spinPhase
  split_ifs with l r <;> first | tauto | simp [mul_comm]

theorem phase_refl_factor (μ : Fin 4) (p : Factor) :
    rawQuarter (reflFactor μ p) = (starRingEnd ℂ) (factorPhase p) • reflFactor μ p := by
  obtain ⟨⟨ds,a,b⟩ | ⟨ds,i⟩,c⟩ := p
  · simp [reflFactor,rawQuarter_gen,factorPhase,letterPhase]
  · simp only [reflFactor,map_smul,map_sum,rawQuarter_gen,factorPhase,letterPhase]
    rw [smul_comm ((starRingEnd ℂ) (spinPhase i))]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul,reflect_phase,smul_smul]

theorem raw_reflection (μ : Fin 4) (P : Raw) :
    rawQuarter (refl μ P) = refl μ (rawQuarter P) := by
  induction P using FreeAlgebra.induction with
  | grade0 z => rw [refl_scalar,AlgHom.commutes,AlgHom.commutes,refl_scalar]
  | grade1 p => rw [rawQuarter_gen,map_smulₛₗ,refl_ι,phase_refl_factor]
  | add P Q a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul P Q a b => rw [refl_mul,map_mul,a,b,map_mul,refl_mul]

theorem reflection (μ : Fin 4) (V : Label) :
    lQuarter (lrefl μ V) = lrefl μ (lQuarter V) := by
  obtain ⟨P,h⟩ := exists_raw V
  exact Subtype.ext (by rw [lQuarter_mk _ _ (lrefl_mk μ V P h),
    lrefl_mk _ _ _ (lQuarter_mk V P h),raw_reflection])

end LatticeCharacter

#print axioms LatticeCharacter.reflect_phase
#print axioms LatticeCharacter.phase_refl_factor
#print axioms LatticeCharacter.raw_reflection
#print axioms LatticeCharacter.reflection
