import B7ActualOldActualMagneticContractibleLocalHaar432
import B7ActualOldNativeDoubledNodeAP432

/-! Actual original magnetic P transition diagonal signs and the A
antiperiodic spin seam as a lifted site sign on its double cover. -/
noncomputable section
namespace B7ActualOldLocalMagneticRead
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

theorem omega0_color : (fun a b:Fin 3=>adjColor omega0 a b)=
    Matrix.diagonal ![(1:ℝ),-1,-1]:=by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [adjColor,omega0,fundamental,XuGap.ActualSU2HaarU01.mat,traceReal,colorBasis,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.I_mul_I]

theorem omega1_color : (fun a b:Fin 3=>adjColor omega1 a b)=
    Matrix.diagonal ![(-1:ℝ),1,-1]:=by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [adjColor,omega1,fundamental,XuGap.ActualSU2HaarU01.mat,traceReal,colorBasis,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.I_mul_I]

variable {n:ℕ}[NeZero n][n.AtLeastTwo]

def sheetSign (z:Fin (2*n)):ℂ:=if n≤z.val then -1 else 1
def liftSpinSign (z:Site (2*n)):ℂ:=
  sheetSign z.1*sheetSign z.2.1*sheetSign z.2.2.1*sheetSign z.2.2.2

theorem sheetSign_sq (z:Fin (2*n)):sheetSign z*sheetSign z=1:=by
  unfold sheetSign;split <;> norm_num

theorem sheetSign_step (z:Fin (2*n)):
    sheetSign z*sheetSign (z+1)=
      if (reduce n z).val+1=n then -1 else 1:=by
  have hn:2≤n:=Nat.AtLeastTwo.prop
  have hz:=z.isLt
  have hv:(z+1).val=(z.val+1)%(2*n):=by
    simp [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<2*n)]
  simp only [sheetSign,reduce,hv]
  by_cases h:z.val+1=2*n
  · rw [h,Nat.mod_self]
    have hr:z.val%n=n-1:=by rw [Nat.mod_eq_sub_mod (by omega : n≤z.val),Nat.mod_eq_of_lt (by omega : z.val-n<n)]; omega
    simp [show n≤z.val by omega,show ¬n≤0 by omega,hr,show n-1+1=n by omega]
  · simp only [Nat.mod_eq_of_lt (by omega : z.val+1<2*n)]
    by_cases h1:n≤z.val
    · have hr:z.val%n=z.val-n:=by
        rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt (by omega : z.val-n<n)]
      simp [h1,show n≤z.val+1 by omega,hr,show z.val-n+1≠n by omega]
    · simp only [Nat.mod_eq_of_lt (by omega : z.val<n)]
      by_cases h2:z.val+1=n
      · simp [h1,h2]
      · simp [h1,h2,show ¬n≤z.val+1 by omega]

theorem actual_AP_spin_lift (z:Site (2*n))(a:Fin 4):
    liftSpinSign z*liftSpinSign (advance z a)=spinSeam (fold z) a:=by
  rcases z with ⟨z0,z1,z2,z3⟩
  fin_cases a <;> simp [liftSpinSign,advance,fold,spinSeam,coord]
  · calc
      _=(sheetSign z0*sheetSign (z0+1))*(sheetSign z1*sheetSign z1)*(sheetSign z2*sheetSign z2)*(sheetSign z3*sheetSign z3):=by ring
      _=_:=by rw [sheetSign_step,sheetSign_sq,sheetSign_sq,sheetSign_sq];simp
  · calc
      _=(sheetSign z0*sheetSign z0)*(sheetSign z1*sheetSign (z1+1))*(sheetSign z2*sheetSign z2)*(sheetSign z3*sheetSign z3):=by ring
      _=_:=by rw [sheetSign_step,sheetSign_sq,sheetSign_sq,sheetSign_sq];simp
  · calc
      _=(sheetSign z0*sheetSign z0)*(sheetSign z1*sheetSign z1)*(sheetSign z2*sheetSign (z2+1))*(sheetSign z3*sheetSign z3):=by ring
      _=_:=by rw [sheetSign_step,sheetSign_sq,sheetSign_sq,sheetSign_sq];simp
  · calc
      _=(sheetSign z0*sheetSign z0)*(sheetSign z1*sheetSign z1)*(sheetSign z2*sheetSign z2)*(sheetSign z3*sheetSign (z3+1)):=by ring
      _=_:=by rw [sheetSign_step,sheetSign_sq,sheetSign_sq,sheetSign_sq];simp

end B7ActualOldLocalMagneticRead
