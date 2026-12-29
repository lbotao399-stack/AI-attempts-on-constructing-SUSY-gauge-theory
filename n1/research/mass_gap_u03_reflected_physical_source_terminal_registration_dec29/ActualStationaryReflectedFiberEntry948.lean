import XuGap.ActualStationaryReflectedFiber948
import NativeSlots

/-! The original physical pretransport block entry becomes the same
per-term pushFamily coefficient using actual unitary spin chart. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedFiberEntry948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualStationaryReflectedFiber948
open XuGap.MagneticSpin947 XuGap.ActualNativeBandHaar

theorem physical_fiber (u:Fiber) (c:Fin 3) (s:Fin 4):
    u c s=spinPhase s * R u c (spinLabel s) := by
  have e := congrArg (fun z:Spin=>z s) (spin_cancel (u c))
  change toPhysical (fromSpin (u c)) s = u c s at e
  change u c s=spinPhase s * fromSpin (u c) (spinLabel s)
  rw [←e]
  fin_cases s <;> simp [toPhysical,spinPhase,spinLabel]

theorem symm_basis (b:CIndex):
    R.symm (colorBasis b)=spinPhase (spinLabel.symm b.2) • colorBasis (b.1,spinLabel.symm b.2) := by
  apply PiLp.ext
  intro c
  apply PiLp.ext
  intro s
  rw [physical_fiber (R.symm (colorBasis b)) c s, R.apply_symm_apply]
  rcases b with ⟨d,j⟩
  change spinPhase s * colorBasis (d,j) c (spinLabel s) =
    (spinPhase (spinLabel.symm j) • colorBasis (d,spinLabel.symm j)) c s
  by_cases hc:c=d
  · subst c
    simp only [colorBasis_apply,if_pos rfl,PiLp.smul_apply,smul_eq_mul]
    fin_cases s <;> fin_cases j <;> simp [basisSpin,EuclideanSpace.single_apply,spinLabel,spinPhase]
  · simp [colorBasis_apply,hc,PiLp.smul_apply]

theorem reflected_fiber_entry (A:COp) (a b:CIndex):
    colorEntry (fiberPush A) a b =
      star (spinPhase (spinLabel.symm a.2)) *
      colorEntry A (a.1,spinLabel.symm a.2) (b.1,spinLabel.symm b.2) *
      spinPhase (spinLabel.symm b.2) := by
  simp only [colorEntry,colorBasis_inner,fiberPush_apply,symm_basis,map_smul,PiLp.smul_apply,smul_eq_mul]
  let u:=A (colorBasis (b.1,spinLabel.symm b.2))
  have hh:=physical_fiber u a.1 (spinLabel.symm a.2)
  rw [Equiv.apply_symm_apply] at hh
  change spinPhase (spinLabel.symm b.2) * R u a.1 a.2 =
    star (spinPhase (spinLabel.symm a.2)) * u a.1 (spinLabel.symm a.2) * spinPhase (spinLabel.symm b.2)
  rw [hh,←mul_assoc,phase_star,one_mul]
  ring

end XuGap.ActualStationaryReflectedFiberEntry948
end
#print axioms XuGap.ActualStationaryReflectedFiberEntry948.physical_fiber
#print axioms XuGap.ActualStationaryReflectedFiberEntry948.symm_basis
#print axioms XuGap.ActualStationaryReflectedFiberEntry948.reflected_fiber_entry
