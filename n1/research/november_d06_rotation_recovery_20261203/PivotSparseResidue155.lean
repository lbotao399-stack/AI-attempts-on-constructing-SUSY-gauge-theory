import Lean.Elab.Tactic.Omega

namespace D06PivotSparseResidue155

/-- A witness two residues away cannot share an elementary cell with a candidate.
    The premises express one coordinate of any pair of unit plaquette edge bases. -/
theorem noAdjacencyMod5 (w c : Int)
    (hw : w % 5 = (c+2) % 5) :
    ¬ (c-1 ≤ w ∧ w ≤ c+1) := by
  omega

#print axioms noAdjacencyMod5
end D06PivotSparseResidue155
