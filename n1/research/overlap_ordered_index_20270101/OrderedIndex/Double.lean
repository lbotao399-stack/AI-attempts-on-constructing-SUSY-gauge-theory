import OrderedIndex.Family

/-! The two-term mean is sufficient after parity symmetrization. Its compatibility with antilinear reflections is exact. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr}

def halfTurnMean (R : Renormalization tr) := midpoint R (conjugate R)

theorem family_mean (R : Renormalization tr) (V : Label) :
    fam (halfTurnMean R) V = (2:ℂ)⁻¹ • (fam R V +
      familyQuarter (fam R (lQuarter (lQuarter (lQuarter V))))) := rfl

theorem mean_quarter (h : Covariant R) (V : Label) :
    fam (halfTurnMean R) (lQuarter V) = familyQuarter (fam (halfTurnMean R) V) := by
  rw [family_mean, family_mean, lQuarter_four, map_smul, map_add, family_square, ← h.par,
      ← LatticeCharacter.square, lQuarter_four (lQuarter V), add_comm]

theorem mean_reflection (h : Covariant R) (μ : Fin 4) (V : Label) :
    fam (halfTurnMean R) (lrefl μ V) = frefl μ (fam (halfTurnMean R) V) := by
  simp only [family_mean, reflection, h.refl, family_reflect, map_smulₛₗ,
    map_inv₀, map_ofNat, map_add]

theorem mean_covariant (h : Covariant R) : Covariant (halfTurnMean R) :=
  ⟨mean_reflection h,aligned_parity ((aligned_iff _).mpr (mean_quarter h))⟩

end OrderedIndex

#print axioms OrderedIndex.family_mean
#print axioms OrderedIndex.mean_quarter
#print axioms OrderedIndex.mean_reflection
#print axioms OrderedIndex.mean_covariant
