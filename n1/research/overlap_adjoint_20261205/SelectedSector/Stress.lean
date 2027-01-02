import SelectedSector.Current
import XuGap.ActualCommonMeasuredStressIdentify

/-! The full common stress is determined before selecting any fibre.
The mixed block includes its antisymmetric trace correction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1600000

open NativeSchwartz

variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def Current.diagonal (d i k : Fin 2) : W :=
  (1/2:ℂ) • (((descentPhase • Q k) ((descentPhase • bar d) (J.J i d)) -
    actualCommonClassDeriv Q bar k d (J.J i d)) +
    ((descentPhase • Q i) ((descentPhase • bar d) (J.J k d)) -
    actualCommonClassDeriv Q bar i d (J.J k d)))

def Current.mixed : Fin 2 → Fin 2 → W :=
  actualCommonStressMixed (fun i => descentPhase • Q i) (fun i => descentPhase • bar i)
    (actualCommonClassDeriv Q bar) J.J

def Current.cross (i k : Fin 2) : W :=
  J.mixed i k - spinEpsilon i k • ((2:ℂ) • (J.mixed 0 1 - J.mixed 1 0))

def Current.stress : SpinStress W := fun x y =>
  (Complex.I * ((2:ℝ):ℂ))⁻¹ •
    (if x.2 = y.2 then J.diagonal x.2 x.1 y.1
     else if x.2 = 0 then J.cross x.1 y.1 else J.cross y.1 x.1)

theorem Current.symmetric (x y : SpinSlot) : J.stress x y = J.stress y x := by
  obtain ⟨i,d⟩ := x
  obtain ⟨k,t⟩ := y
  have e (a : Fin 2) : J.diagonal a i k = J.diagonal a k i := by
    rw [Current.diagonal,Current.diagonal,add_comm]
  fin_cases d <;> fin_cases t <;> simp [Current.stress,e]

def Current.blocks (U : SpinStress W) : Prop :=
  ActualCommonFullStressBlocks (fun i => descentPhase • Q i) (fun i => descentPhase • bar i)
    (actualCommonClassDeriv Q bar) J.J U (κ:=2)

theorem Current.stress_blocks : J.blocks J.stress := by
  have h : Complex.I * ((2:ℝ):ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by norm_num)
  refine ⟨J.symmetric,fun i k => ?_,fun i k => ?_,fun i k => ?_⟩
  all_goals rw [Current.stress,smul_inv_smul₀ h]
  · exact if_pos rfl
  · rw [if_neg (by decide : (0:Fin 2) ≠ 1),if_pos rfl]
    rfl
  · exact if_pos rfl

theorem Current.unique_stress {U : SpinStress W} (hU : J.blocks U) : U = J.stress := by
  have h : Complex.I * ((2:ℝ):ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by norm_num)
  have e (i k : Fin 2) : U (i,0) (k,1) = J.stress (i,0) (k,1) :=
    smul_right_injective W h ((hU.2.2.1 i k).trans (J.stress_blocks.2.2.1 i k).symm)
  funext ⟨i,d⟩ ⟨k,t⟩
  fin_cases d <;> fin_cases t
  · exact smul_right_injective W h ((hU.2.1 i k).trans (J.stress_blocks.2.1 i k).symm)
  · exact e i k
  · exact (hU.1 _ _).trans ((e k i).trans (J.symmetric _ _))
  · exact smul_right_injective W h ((hU.2.2.2 i k).trans (J.stress_blocks.2.2.2 i k).symm)

#print axioms XuGap.SelectedSector.Current.diagonal
#print axioms XuGap.SelectedSector.Current.mixed
#print axioms XuGap.SelectedSector.Current.cross
#print axioms XuGap.SelectedSector.Current.stress
#print axioms XuGap.SelectedSector.Current.symmetric
#print axioms XuGap.SelectedSector.Current.blocks
#print axioms XuGap.SelectedSector.Current.stress_blocks
#print axioms XuGap.SelectedSector.Current.unique_stress
end XuGap.SelectedSector
