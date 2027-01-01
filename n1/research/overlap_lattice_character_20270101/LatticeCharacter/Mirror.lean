import LatticeCharacter.Clover
import LatticeCharacter.Plus
import LatticeCharacter.Reflection

/-! Read the other chiral current by reflection, on the same list of names. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.NameList LatticeDag.FieldNodes
open LatticeSymm
open LatticeDag.Action
namespace LatticeCharacter

theorem mirrored_J {n : Names} (m : MirrorNames n) {s t : ℂ} (e : n.J = current s t)
    (μ : Fin 4) (i : Fin 2) : lQuarter (n.Jb μ i) = Complex.I • n.Jb μ i := by
  have p : n.Jb μ i = -(sg μ • ρ (n.J μ i)) := by
    rw [m.J,smul_neg,neg_neg,smul_smul,sg_sq,one_smul]
  rw [p,e,map_neg,map_smul,ρ,reflection,clover,map_smulₛₗ]
  simp only [map_neg,Complex.conj_I,neg_neg,smul_neg,smul_smul,mul_comm]

theorem mirrored_plus {n : Names} (m : MirrorNames n) (h : PlusName n) :
    lQuarter n.φb = -n.φb := by
  obtain ⟨a,ha,e⟩ := m.φ
  apply (smul_right_injective _ ha)
  change a • lQuarter n.φb = a • -n.φb
  rw [← map_smul,smul_neg,← e,ρ,reflection,plus_name h,map_neg]

end LatticeCharacter

#print axioms LatticeCharacter.mirrored_J
#print axioms LatticeCharacter.mirrored_plus
