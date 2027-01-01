import SeaLocal.Result

/-! The charge column has a unique nonzero entry in the other slot of the same Weyl block. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
variable {n : ℕ} {A : Op n}

theorem spin_column {i k : Fin 4} (e : signSpin i = signSpin k) (h : i ≠ k) :
    chargeSpin k i ≠ 0 ∧ ∀ l, l ≠ k → chargeSpin l i = 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [signSpin] at h e
  all_goals
    constructor
    · norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_succ]
    · intro l
      fin_cases l <;> norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_succ]

theorem charge_column {j k : Slot n} (e : signSpin j.2.1 = signSpin k.2.1)
    (p : (j.1,j.2.2) = (k.1,k.2.2)) (h : j ≠ k) :
    charge k j ≠ 0 ∧ ∀ l, l ≠ k → charge l j = 0 := by
  rcases j with ⟨x,i,a⟩
  rcases k with ⟨y,b,c⟩
  simp only [Prod.mk.injEq] at p
  obtain ⟨rfl,rfl⟩ := p
  obtain ⟨nz,rest⟩ := spin_column (i:=i) (k:=b) e (by simpa using h)
  constructor
  · simpa only [ActualFiniteSU2OverlapU01.charge,liftSpin,if_true,and_self] using nz
  · rintro ⟨z,l,d⟩ q
    by_cases ex : z = x <;> by_cases ea : d = a <;> simp [ActualFiniteSU2OverlapU01.charge,liftSpin,ex,ea]
    exact rest l (by simpa [ex,ea] using q)

#print axioms XuGap.SeaIsotropy.spin_column
#print axioms XuGap.SeaIsotropy.charge_column

end XuGap.SeaIsotropy
