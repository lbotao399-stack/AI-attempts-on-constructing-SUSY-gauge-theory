import SeaTranslations.Clifford

/-! On a given spin coordinate the spin reflection has a single nonzero coefficient, at the opposite chirality. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

theorem spin_location (μ l k : Fin 4) (h : k ≠ otherSpin μ l) :
    reflectSpin (clifford μ) l k = 0 := by
  change (Complex.I • (gradingSpin * gammaSpin μ)) l k = 0
  simp [Matrix.mul_apply,spin_entry]
  right
  rw [spin_formula,if_neg (Ne.symm h)]

theorem spin_row (x : Site n) (μ l : Fin 4) (a : Fin 3) :
    At (spin (clifford μ)) (x,l,a) (x,otherSpin μ l,a) :=
  lifted_slot (spin_location μ l) x a

theorem two_flips {α : Type*} (f : Fin 4 → α) (μ : Fin 4)
    (h : ∀ ν, ν ≠ μ → ∀ l, f l = f (otherSpin ν l)) (l : Fin 4) :
    f l = f 0 := by
  have h02 : f 0 = f 2 := by
    by_cases e : (2:Fin 4) = μ
    · exact h 3 (by rw [← e]; decide) 0
    exact h 2 e 0
  have h03 : f 0 = f 3 := by
    by_cases e : (0:Fin 4) = μ
    · exact h 1 (by rw [← e]; decide) 0
    exact h 0 e 0
  have h12 : f 1 = f 2 := by
    by_cases e : (0:Fin 4) = μ
    · exact h 1 (by rw [← e]; decide) 1
    exact h 0 e 1
  fin_cases l
  · rfl
  · exact h12.trans h02.symm
  · exact h02.symm
  · exact h03.symm

#print axioms XuGap.SeaTranslations.spin_location
#print axioms XuGap.SeaTranslations.spin_row
#print axioms XuGap.SeaTranslations.two_flips

end XuGap.SeaTranslations
