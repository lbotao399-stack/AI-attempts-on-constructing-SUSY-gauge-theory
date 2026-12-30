import SelectedSector.TimeCommute

/-! The graded Jacobi identity holds after the OS null quotient.
In two spin components its antisymmetry and the time trace force
all four mixed entries to commute with each charge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}
variable (D : Variations S V)

local notation "M" => originalRawMixedOp851 D.q D.bar

def Variations.commutator (i j k : Fin 2) (w : V) : S.resolution.smooth :=
  D.read (M i j (D.q k w)) - D.read (D.q k (M i j w))

theorem Variations.jacobi (i j k : Fin 2) (w : V) :
    D.commutator i j k w + D.commutator k j i w = 0 := by
  have hb := originalWordFlux_kernelBar851 S D.read (D.q j) (D.bar j) (D.adjoint j)
    _ (D.qq i k w)
  have hq := D.qq k i (D.bar j w)
  calc
    _ = D.read (D.bar j (D.q i (D.q k w) + D.q k (D.q i w))) -
        D.read (D.q k (D.q i (D.bar j w)) + D.q i (D.q k (D.bar j w))) := by
          simp only [Variations.commutator,originalRawMixedOp851,LinearMap.add_apply,
            Module.End.mul_apply,map_add]
          abel
    _ = 0 := by rw [hb,hq,sub_zero]

theorem Variations.diagonal (i j : Fin 2) (w : V) : D.commutator i j i w = 0 := by
  have he := D.jacobi i j i w
  rw [←two_smul ℂ,smul_eq_zero] at he
  exact he.resolve_left two_ne_zero

variable {D} [CompleteSpace H] (h : Directions D) (ht : TimeWard D)
include h ht

theorem Directions.trace_commute (k : Fin 2) (w : V) :
    D.commutator 0 0 k w + D.commutator 1 1 k w = 0 := by
  have he := h.commute_time ht k w
  have hm : D.p 0 = (1/4:ℂ) • (M 0 0 + M 1 1) := rfl
  rw [hm,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,map_smul] at he
  have hk := (smul_right_injective S.resolution.smooth (by norm_num : (1/4:ℂ) ≠ 0)) he
  simp only [LinearMap.add_apply,map_add] at hk
  rw [Variations.commutator,Variations.commutator,sub_add_sub_comm,hk,sub_self]

theorem Directions.full_commute (i j k : Fin 2) (w : V) :
    D.commutator i j k w = 0 := by
  have hz₀ := h.trace_commute ht 0 w
  have hz₁ := h.trace_commute ht 1 w
  rw [D.diagonal,zero_add] at hz₀
  rw [D.diagonal,add_zero] at hz₁
  have he := D.jacobi i j k w
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact D.diagonal _ _ _ | exact hz₀ | exact hz₁ |
      simpa only [Fin.reduceFinMk,hz₀,hz₁,add_zero] using he

#print axioms XuGap.SelectedSector.Variations.commutator
#print axioms XuGap.SelectedSector.Variations.jacobi
#print axioms XuGap.SelectedSector.Variations.diagonal
#print axioms XuGap.SelectedSector.Directions.trace_commute
#print axioms XuGap.SelectedSector.Directions.full_commute
end XuGap.SelectedSector
