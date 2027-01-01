import ActualOldNativeLocalAdjointNorm432
import XuGap.ActualU1AdjointAlgebraU01

/-! Literal original ActualPhysicalStationaryFrame432 exp
declarations split. Entire cos/sinc series depend on invariant
squared color radius, so exact root matrix conjugation is
algebraic and does not assume convergence separately. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
noncomputable section

def actualFrameCosSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j):ℝ)

def actualFrameSincSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j+1):ℝ)

def actualFrameLie (v:Fin 3→ℝ):Mat2:=∑c,(v c:ℂ) • colorBasis c

def actualFrameExp (v:Fin 3→ℝ):Mat2:=
  let s:=∑c,v c^2
  (actualFrameCosSeries s:ℂ) • (1:Mat2)+(actualFrameSincSeries s:ℂ) • actualFrameLie v

def actualOldRootColorRotate432(u:SU2)(v:Fin 3→ℝ):Fin 3→ℝ:=
  fun c=>∑b:Fin 3,adjColor u c b*v b

theorem actualOldFrameLieGauge432(u:SU2)(v:Fin 3→ℝ):
    actualFrameLie (actualOldRootColorRotate432 u v)=
      fundamental u*actualFrameLie v*fundamental u⁻¹:=by
  unfold actualFrameLie actualOldRootColorRotate432
  rw [fund_inv]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,adjoint_expand,
    Finset.smul_sum,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem actualOldFrameExpGauge432(u:SU2)(v:Fin 3→ℝ):
    actualFrameExp (actualOldRootColorRotate432 u v)=
      fundamental u*actualFrameExp v*fundamental u⁻¹:=by
  have hn:∑c,(actualOldRootColorRotate432 u v c)^2=∑c,v c^2:=
    Step17Source.Occupied.Marked.actualOldAdjColorNorm432 u v
  unfold actualFrameExp
  rw [hn,actualOldFrameLieGauge432]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one]
  rw [fund_inv,fund_unitaryR]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameExpGauge432
