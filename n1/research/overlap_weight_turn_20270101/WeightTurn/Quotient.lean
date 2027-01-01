import WeightTurn.Isolate
import WeightTurn.Invariant
import LatticeDag.OneMap

/-! Canonical homogeneous components of the actual polynomial quotient. Their definition does not involve a regulator, field equation or a chosen section. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

open LatticeDag.OneMap
def classical (m : ℕ) : Module.End ℂ Classical :=
  classicalZero.mapQ classicalZero (piece m) (fun _ hp => relation hp m)

theorem classical_mk (m : ℕ) (P : Raw) :
    classical m (classicalZero.mkQ P) = classicalZero.mkQ (piece m P) := rfl

theorem lands (m : ℕ) (V : Label) : classical m V.val ∈ labelsUpTo m := by
  obtain ⟨n,P,p,e⟩ := exists_dim V
  exact ⟨piece m P, gauge_dim p m,by rw [← classical_mk,e];rfl⟩

def part (m : ℕ) : Module.End ℂ Label :=
  ((classical m).comp labels.subtype).codRestrict labels fun V =>
    Submodule.mem_iSup_of_mem m (lands m V)

theorem fixed (m : ℕ) (V : Label) : part m V ∈ Label.dim m := lands _ _

theorem at_rep (m : ℕ) {V : Label} {P : Raw} (e : V.val = classicalZero.mkQ P) :
    (part m V).val = classicalZero.mkQ (piece m P) := by
  change classical m V.val = _
  rw [e,classical_mk]

theorem part_zero {m n : ℕ} {V : Label} (h : V ∈ Label.dim n) (k : n < m) :
    part m V = 0 := by
  obtain ⟨P,p,e⟩ := h
  exact Subtype.ext (by rw [at_rep m e.symm, above p.1 k,map_zero];rfl)

theorem parts {n : ℕ} {V : Label} (h : V ∈ Label.dim n) :
    ∑ m ∈ Finset.range (n+1), part m V = V := by
  obtain ⟨P,p,e⟩ := h
  have a : V.val = classicalZero.mkQ P := e.symm
  apply Subtype.ext
  change labels.subtype (∑ m ∈ Finset.range (n+1), part m V) = V.val
  rw [map_sum]
  simp only [Submodule.subtype_apply,at_rep _ a,← map_sum, recover p.1,a]

end WeightTurn

#print axioms WeightTurn.classical_mk
#print axioms WeightTurn.lands
#print axioms WeightTurn.fixed
#print axioms WeightTurn.at_rep
#print axioms WeightTurn.part_zero
#print axioms WeightTurn.parts
