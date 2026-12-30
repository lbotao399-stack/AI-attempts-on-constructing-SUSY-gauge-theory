import SectorFourth.Bilinear
import SectorFourth.Isolated

/-! An isolated displaced vertex kills its whole pairing sum at infinite separation. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

theorem moved_zero (v : Fin k → Site) (a : Fin k → Colour) {d : Fin k → Bool}
    (h : d ≠ fun _ => false) : wickValue axis (monomial v (a,d)) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, d j = true := by
    by_contra! hh
    exact h (funext fun i => by specialize hh i; cases he : d i <;> simp_all)
  apply wick_isolated axis _ ⟨v j,a j,true,false⟩
  · exact List.mem_flatten.mpr
      ⟨spinPair (v j) (a j) (d j),List.mem_ofFn.mpr ⟨j,rfl⟩,by simp [spinPair,hj]⟩
  · intro x; simp [axis]
  · intro x; simp [axis]

def fixedWord (v : Fin k → Site) (a : Fin k → Colour) :=
  monomial v (a,fun _ => false)

theorem direct_axis (v : Fin k → Site) :
    direct (bilinear v) axis = ∑ a : Fin k → Colour,
      (∏ j, sign (v j)) * wickValue axis (fixedWord v a) := by
  rw [direct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [bilinear,prefactor,fixedWord]
  · intro d _ hd
    change prefactor v (a,d) * wickValue axis (monomial v (a,d)) = 0
    rw [moved_zero v a hd,mul_zero]
  · simp

#print axioms SectorFourth.moved_zero
#print axioms SectorFourth.fixedWord
#print axioms SectorFourth.direct_axis

end SectorFourth
end
