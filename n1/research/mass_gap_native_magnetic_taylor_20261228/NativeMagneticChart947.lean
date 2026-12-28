import XuGap.NativeChartSample947
import XuGap.MagneticPhysicalSeam947
namespace XuGap.NativeMagneticChart947
noncomputable section
open scoped BigOperators
open Real Finset
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeChartPartition947 XuGap.NativeChartProduct947 XuGap.NativeChartSample947
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947 XuGap.MagneticPhysicalSeam947

def chartIndex (c:Chart) (x:Position) : Fin 4→ℤ :=
  fun i=>⌊x i-chartCenter (c i)+1/2⌋

theorem chartLift_eq (c:Chart) (x:Position):
    chartLift c x=fun i=>x i-(chartIndex c x i:ℝ):=rfl

theorem chartIndex_shift (c:Chart) (x:Position) (j:Fin 4):
    chartIndex c (shiftCoord j 1 x)=chartIndex c x+Pi.single j 1:=by
  funext i
  by_cases hi:i=j
  · subst i
    simp only [chartIndex,shiftCoord,Function.update_self,Pi.add_apply,Pi.single_eq_same]
    rw [show x j+1-chartCenter (c j)+1/2=x j-chartCenter (c j)+1/2+(1:ℤ) by push_cast; ring,Int.floor_add_intCast]
  · simp [chartIndex,shiftCoord,hi,Pi.single_eq_of_ne hi]

theorem chartLift_shift (c:Chart) (x:Position) (j:Fin 4):
    chartLift c (shiftCoord j 1 x)=chartLift c x:=by
  simp only [chartLift_eq,chartIndex_shift]
  funext i
  by_cases hi:i=j
  · subst i
    simp [shiftCoord]
  · simp [shiftCoord,hi,Pi.single_eq_of_ne hi]

theorem circle_integer_zero (z:ℤ) : ((z:ℝ):UnitAddCircle)=0:=by
  rw [show (z:ℝ)=z•(1:ℝ) by simp [zsmul_eq_mul],AddCircle.coe_zsmul]
  rw [AddCircle.coe_period]
  simp

theorem chartLift_circle (c:Chart) (x:Position) (i:Fin 4) :
    (chartLift c x i:UnitAddCircle)=(x i:UnitAddCircle):=by
  rw [chartLift_eq,AddCircle.coe_sub,circle_integer_zero,sub_zero]

/-- Exact integer-lift transition for the original two-plane
positive charged line bundle, with its untouched y periods. -/
def integerPhase (m n:ℕ) (a:Fin 4→ℤ) (x:Position):ℂ :=
  fourier ((m:ℤ)*a 0) (x 1:UnitAddCircle)*fourier ((n:ℤ)*a 2) (x 3:UnitAddCircle)

theorem integerPhase_norm (m n:ℕ) (a:Fin 4→ℤ) (x:Position) : ‖integerPhase m n a x‖=1:=by
  unfold integerPhase
  rw [norm_mul]
  rw [show ‖fourier ((m:ℤ)*a 0) (x 1:UnitAddCircle)‖=1 from Circle.norm_coe _,
    show ‖fourier ((n:ℤ)*a 2) (x 3:UnitAddCircle)‖=1 from Circle.norm_coe _,one_mul]

theorem integerPhase_add (m n:ℕ) (a b:Fin 4→ℤ) (x:Position):
    integerPhase m n (a+b) x=integerPhase m n a x*integerPhase m n b x:=by
  simp only [integerPhase,Pi.add_apply,mul_add,fourier_add]
  ring

theorem integerPhase_axis (m n:ℕ) (j:Fin 4) (x:Position):
    integerPhase m n (Pi.single j 1) x=phase m n j x:=by
  fin_cases j <;> simp [integerPhase,phase,Pi.single_apply]

theorem integerPhase_chartLift (m n:ℕ) (c:Chart) (a:Fin 4→ℤ) (x:Position) :
    integerPhase m n a (chartLift c x)=integerPhase m n a x:=by simp [integerPhase,chartLift_circle]

def chartTransition (m n:ℕ) (c:Chart) (x:Position):ℂ :=
  integerPhase m n (chartIndex c x) (chartLift c x)

theorem chartTransition_norm (m n:ℕ) (c:Chart) (x:Position):‖chartTransition m n c x‖=1:=
  integerPhase_norm _ _ _ _

/-- Exact physical seam of the chart reassembly, including an
integer chart lift across the original magnetic unit face. -/
theorem chartTransition_shift (m n:ℕ) (c:Chart) (x:Position) (j:Fin 4):
    chartTransition m n c (shiftCoord j 1 x)=phase m n j x*chartTransition m n c x:=by
  unfold chartTransition
  rw [chartIndex_shift,chartLift_shift,integerPhase_add,integerPhase_chartLift m n c (Pi.single j 1) x,integerPhase_axis]
  ring

def chargedReassemble (m n:ℕ) (w:Chart→Position→Spin) (x:Position):Spin :=
  ∑ c:Chart,(chartCutoff c x:ℂ) • (chartTransition m n c x • w c (chartLift c x))

/-- The reconstructed field has exactly the original magnetic seam,
without differentiating a discontinuous chart selector. -/
theorem chargedReassemble_seam (m n:ℕ) (w:Chart→Position→Spin) (j:Fin 4) (x:Position):
    chargedReassemble m n w (shiftCoord j 1 x)=phase m n j x • chargedReassemble m n w x:=by
  unfold chargedReassemble
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [chartCutoff_unit_period,chartTransition_shift,chartLift_shift]
  simp only [smul_smul]
  congr 1
  ring

end
end XuGap.NativeMagneticChart947
#print axioms XuGap.NativeMagneticChart947.chartLift_eq
#print axioms XuGap.NativeMagneticChart947.chartIndex_shift
#print axioms XuGap.NativeMagneticChart947.chartLift_shift
#print axioms XuGap.NativeMagneticChart947.circle_integer_zero
#print axioms XuGap.NativeMagneticChart947.chartLift_circle
#print axioms XuGap.NativeMagneticChart947.integerPhase_norm
#print axioms XuGap.NativeMagneticChart947.integerPhase_add
#print axioms XuGap.NativeMagneticChart947.integerPhase_axis
#print axioms XuGap.NativeMagneticChart947.integerPhase_chartLift
#print axioms XuGap.NativeMagneticChart947.chartTransition_norm
#print axioms XuGap.NativeMagneticChart947.chartTransition_shift
#print axioms XuGap.NativeMagneticChart947.chargedReassemble_seam
