import LatticeCharacter.Spin
import LatticeCharacter.Labels
import LatticeSymm.Names

/-! The two current summands have the same axial character on the upper block. The formula holds for arbitrary complex mixing. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.NameList LatticeDag.FieldNodes
open LatticeSymm
namespace LatticeCharacter

theorem raw_pair (a b i : Fin 4) :
    rawQuarter (rawPair a b i) = spinPhase i • rawPair a b i := by
  simp only [rawPair,map_sum,map_mul,rawQuarter_gen,factorPhase,letterPhase,
    one_smul,Finset.smul_sum,mul_smul_comm]

theorem label_pair (a b i : Fin 4) :
    lQuarter (pair a b i) = spinPhase i • pair a b i := by
  apply Subtype.ext
  change cQuarter (classicalZero.mkQ (rawPair a b i)) = spinPhase i • _
  rw [cQuarter_mk,raw_pair,map_smul]
  rfl

def Weight (z : ℂ) (f : Column) : Prop :=
  ∀ i, lQuarter (f i) = (z * spinPhase i) • f i

theorem Weight.gamma {z : ℂ} {f : Column} (w : Weight z f) (μ : Fin 4) :
    Weight (-z) (act (gammaSpin μ) f) := by
  intro i
  simp only [act,map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w j,smul_smul,smul_smul]
  congr 1
  linear_combination z * gamma_flip μ i j

theorem pair_weight (a b : Fin 4) : Weight 1 (pair a b) :=
  fun i => by rw [one_mul,label_pair]

theorem T_weight (ν : Fin 4) : Weight (-1) (currentT ν) := by
  intro i
  simp only [currentT,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => (pair_weight ν b).gamma b i

theorem S_weight (ν : Fin 4) : Weight (-1) (currentS ν) := by
  intro i
  unfold currentS
  rw [map_smul,smul_comm ((-1:ℂ) * spinPhase i) (1 / 2 : ℂ)]
  congr 1
  simp only [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simpa only [neg_neg] using (((pair_weight a b).gamma ν).gamma b).gamma a i

theorem clover (s t : ℂ) (μ : Fin 4) (i : Fin 2) :
    lQuarter (current s t μ i) = -Complex.I • current s t μ i := by
  have h : spinPhase (upper i) = Complex.I := if_pos i.isLt
  rw [current,map_add,map_smul,map_smul,S_weight _ _,T_weight _ _,h,
      neg_one_mul,smul_add,smul_comm s,smul_comm t]

end LatticeCharacter

#print axioms LatticeCharacter.raw_pair
#print axioms LatticeCharacter.label_pair
#print axioms LatticeCharacter.Weight.gamma
#print axioms LatticeCharacter.pair_weight
#print axioms LatticeCharacter.T_weight
#print axioms LatticeCharacter.S_weight
#print axioms LatticeCharacter.clover
