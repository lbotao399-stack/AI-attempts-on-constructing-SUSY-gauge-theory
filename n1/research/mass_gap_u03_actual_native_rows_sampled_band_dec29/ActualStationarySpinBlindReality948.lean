import XuGap.ActualStationaryRectQuaternion948

/-! Original actual transfer column is color-real and spin-blind,
so commutes with the SAME spin quaternionic action at distinct
source and target finite slot rosters. -/
noncomputable section
namespace XuGap.ActualStationarySpinBlindReality948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectQuaternion948
variable {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [DecidableEq S]

def spinJ (T:Type*) [DecidableEq T] (j:Matrix S S ℂ) : Matrix (T×S) (T×S) ℂ :=
  fun x y=>if x.1=y.1 then j x.2 y.2 else 0

def spinBlind (A:Matrix I J ℝ) : Matrix (I×S) (J×S) ℂ :=
  fun x y=>if x.2=y.2 then (A x.1 y.1:ℂ) else 0

theorem actual_spin_blind_rect (A:Matrix I J ℝ) (j:Matrix S S ℂ) :
    realRect (spinJ I j) (spinJ J j) (spinBlind A) := by
  unfold realRect
  ext ⟨i,s⟩ ⟨k,t⟩
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [spinJ,spinBlind,Matrix.map_apply,apply_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_comm]

end XuGap.ActualStationarySpinBlindReality948
end

#print axioms XuGap.ActualStationarySpinBlindReality948.actual_spin_blind_rect
