import LatticeCharacter.Spin
import LatticeCharacter.Labels
import LatticeDag.Split.Charges.List

/-! The exact character of every admissible plus name, before choosing a limiting theory. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.NameList LatticeDag.FieldNodes
namespace LatticeCharacter

theorem plus_raw : rawQuarter plusRaw = -plusRaw := by
  unfold plusRaw
  rw [map_smul,← smul_neg]
  congr 1
  simp only [map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,map_mul,rawQuarter_gen,rawQuarter_gen,smul_mul_smul_comm,smul_smul]
  simp only [factorPhase,letterPhase,plus_support,neg_smul]

theorem plus_name {n : Names} (h : PlusName n) :
    lQuarter n.φ = -n.φ := by
  obtain ⟨c,_,e⟩ := h
  apply Subtype.ext
  change cQuarter n.φ.val = -n.φ.val
  rw [e,map_smul,cQuarter_mk,plus_raw,map_neg,smul_neg]

end LatticeCharacter

#print axioms LatticeCharacter.plus_raw
#print axioms LatticeCharacter.plus_name
