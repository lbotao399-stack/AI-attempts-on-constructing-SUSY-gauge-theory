import ThermalWords.Concentrate

/-! Only columns outside the existing word and the pivot row can contribute to the extension. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}

def available (w : Fin k → Fin N) (b i : Fin N) := b ≠ i ∧ ∀ l, w l ≠ i

def fixedSlots (w : Fin k → Fin N) (b : Fin N) (T : Kernel N) :=
  ∀ r, ¬available w b r → ∀ c, T r c = basisRow r c

theorem concentrate (X : Kernel N) (w : Fin k → Fin N) (b : Fin N) :
    ∃ (T : Kernel N) (p : Fin N), star T * T = 1 ∧ fixedSlots w b T ∧
      ∀ j, j ≠ p → available w b j → (X*T) b j = 0 := by
  classical
  by_cases t : ∃ j, available w b j
  · obtain ⟨p,hp⟩ := t
    let s := Finset.univ.filter fun c => available w b c ∧ c ≠ p
    have h : p ∉ s := by simp [s]
    obtain ⟨T,q,f,r⟩ := zero_columns X b p s h
    refine ⟨T,p,q,?_,fun j hj a => r j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hj⟩)⟩
    intro i hi
    exact f i (fun ip => hi (ip.symm ▸ hp)) (fun v => hi (Finset.mem_filter.mp v).2.1)
  · exact ⟨1,b,by simp,fun _ _ _ => Matrix.one_apply,fun j _ a => (t ⟨j,a⟩).elim⟩

theorem fixed_basis (e : fixedSlots w b T) (h : ¬available w b i) :
    basisRow i ᵥ* T = basisRow i := by
  funext j
  rw [Matrix.vecMul,dotProduct]
  simpa [basisRow,ite_mul] using e i h j

#print axioms ThermalWords.available
#print axioms ThermalWords.fixedSlots
#print axioms ThermalWords.concentrate
#print axioms ThermalWords.fixed_basis

end ThermalWords
end
