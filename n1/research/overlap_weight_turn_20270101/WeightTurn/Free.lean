import WeightTurn.Quotient
import WeightTurn.Maxwell

/-! The argument descends to the free kernel as well. The free constraints restrict the smooth data. They do not alter evaluation of the polynomial. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

def freePolys : Submodule ℂ Raw :=
  ⨅ Φ : {Φ : Smooth // Φ.Free}, LinearMap.ker Φ.val.value.toLinearMap

theorem free_poly {P : Raw} : P ∈ freePolys ↔ ∀ Φ : Smooth, Φ.Free → Φ.value P = 0 := by
  simp only [freePolys,Submodule.mem_iInf,LinearMap.mem_ker,AlgHom.toLinearMap_apply]
  exact ⟨fun h Φ f => h ⟨Φ,f⟩,fun h Φ => h Φ.val Φ.property⟩

theorem free_block {P : Raw} (h : P ∈ freePolys) (m : ℕ) : piece m P ∈ freePolys := by
  apply isolate freePolys _ m h
  intro Q q
  refine free_poly.mpr fun Φ f => ?_
  have eq := actual 2 Φ Q
  rw [free_poly.mp q _ (free f 2)] at eq
  simpa only [D,Complex.ofReal_ofNat] using eq

theorem free_mk {V : Label} {P : Raw} (e : V.val = classicalZero.mkQ P) :
    V ∈ freeNull ↔ P ∈ freePolys := by
  rw [freeNull,freePolys,Submodule.mem_iInf,Submodule.mem_iInf]
  simp only [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.subtype_apply,e]
  rfl

theorem free_part {V : Label} (h : V ∈ freeNull) (m : ℕ) : part m V ∈ freeNull := by
  obtain ⟨P,p⟩ := exists_raw V
  exact (free_mk (at_rep m p)).mpr (free_block ((free_mk p).mp h) m)

end WeightTurn

#print axioms WeightTurn.free_poly
#print axioms WeightTurn.free_block
#print axioms WeightTurn.free_mk
#print axioms WeightTurn.free_part
