import XuGap.ActualU1AdjointAlgebraU01
import XuGap.ActualU1BlockShiftU01
import XuGap.ActualU1WilsonGapAlgebraU01
import XuGap.ActualMicroscopicRowsU01
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
namespace XuGap.ActualU1WilsonFrameU01
noncomputable section
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualU1BlockShiftU01 ActualU1WilsonGapAlgebraU01 ActualMicroscopicRowsU01

abbrev SpinM := Matrix (Fin 4) (Fin 4) ℂ
abbrev ColorM := Matrix (Fin 3) (Fin 3) ℂ
abbrev FiberM := Matrix (Fin 4×Fin 3) (Fin 4×Fin 3) ℂ
def fiberSpin (M : SpinM) : FiberM := M ⊗ₖ (1:ColorM)
def fiberColor (M : ColorM) : FiberM := (1:SpinM) ⊗ₖ M

theorem kronecker_star (A : SpinM) (B : ColorM) :
    star (A ⊗ₖ B)=star A ⊗ₖ star B := by
  ext i j
  simp [Matrix.kronecker,Matrix.kroneckerMap,star_mul,mul_comm]

theorem fiberSpin_mul (A B:SpinM) : fiberSpin A*fiberSpin B=fiberSpin (A*B) := by
  unfold fiberSpin
  rw [←Matrix.mul_kronecker_mul,one_mul]
theorem fiberColor_mul (A B:ColorM) : fiberColor A*fiberColor B=fiberColor (A*B) := by
  unfold fiberColor
  rw [←Matrix.mul_kronecker_mul,one_mul]
theorem fiberSpin_star (A : SpinM) : star (fiberSpin A)=fiberSpin (star A) := by
  simp [fiberSpin,kronecker_star]
theorem fiberColor_star (A : ColorM) : star (fiberColor A)=fiberColor (star A) := by
  simp [fiberColor,kronecker_star]
theorem fiberSpin_one : fiberSpin 1=1 := Matrix.one_kronecker_one
theorem fiberColor_one : fiberColor 1=1 := Matrix.one_kronecker_one
theorem fiberSpin_neg (A : SpinM) : fiberSpin (-A)=-fiberSpin A := by
  ext i j
  simp [fiberSpin,Matrix.kronecker,Matrix.kroneckerMap]
theorem fiberColor_sub (A B : ColorM) : fiberColor (A-B)=fiberColor A-fiberColor B := by
  ext i j
  simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap,mul_sub]
theorem fiber_spin_color_commute (A : SpinM) (B : ColorM) :
    fiberSpin A*fiberColor B=fiberColor B*fiberSpin A := by
  unfold fiberSpin fiberColor
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul]
  simp

theorem fiberColor_block (A : ColorM) :
    fiberColor A=blockShift (Equiv.refl (Fin 4)) (fun _=>A) := by
  ext i j
  by_cases h:i.1=j.1 <;> simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
    blockShift,Matrix.one_apply,h,eq_comm]
theorem fiberColor_norm_le (A : ColorM) : ‖fiberColor A‖≤‖A‖ := by
  rw [fiberColor_block]
  exact blockShift_norm_le _ _ _ (norm_nonneg _) (fun _=>le_rfl)

theorem advance_retreat {n:ℕ} [NeZero n] (x:Site n) (μ:Fin 4) :
    advance (retreat x μ) μ=x := by
  fin_cases μ <;> simp [advance,retreat]
def advancePerm {n:ℕ} [NeZero n] (μ:Fin 4) : Equiv.Perm (Site n) where
  toFun x := advance x μ
  invFun x := retreat x μ
  left_inv x := retreat_advance x μ
  right_inv x := advance_retreat x μ

theorem advancePerm_comm {n:ℕ} [NeZero n] (μ ν:Fin 4) :
    (advancePerm (n:=n) μ).trans (advancePerm ν)=
      (advancePerm ν).trans (advancePerm μ) := by
  apply Equiv.ext
  intro x
  exact advance_comm x μ ν

theorem advance_coord_other {n:ℕ} [NeZero n] (x:Site n) (μ ν:Fin 4) (hne:μ≠ν) :
    coord (advance x μ) ν=coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp_all [advance,coord]
theorem seam_other {n:ℕ} [NeZero n] (x:Site n) (μ ν:Fin 4) (hne:μ≠ν) :
    spinSeam (advance x μ) ν=spinSeam x ν := by
  simp [spinSeam,advance_coord_other x μ ν hne]

def shiftFiber {n:ℕ} [NeZero n] (U:Config n) (μ:Fin 4) (x:Site n) : FiberM :=
  spinSeam x μ • fiberColor (adMatrix (U (x,μ)))

theorem shift_block {n:ℕ} [NeZero n] (U:Config n) (μ:Fin 4) :
    shift U μ=blockShift (advancePerm μ) (shiftFiber U μ) := by
  ext i j
  by_cases h1:j.1=advance i.1 μ <;> by_cases h2:i.2.1=j.2.1 <;>
    simp [shift,blockShift,advancePerm,shiftFiber,fiberColor,adMatrix,
      Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,h1,h2]

theorem liftSpin_block {n:ℕ} (M:SpinM) :
    liftSpin (n:=n) M=blockShift (Equiv.refl (Site n)) (fun _=>fiberSpin M) := by
  ext i j
  by_cases h1:i.1=j.1 <;> by_cases h2:i.2.2=j.2.2 <;>
    simp [liftSpin,blockShift,fiberSpin,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply,h1,h2,eq_comm]

theorem liftSpin_mul {n:ℕ} (A B:SpinM) :
    liftSpin (n:=n) A*liftSpin B=liftSpin (A*B) := by
  rw [liftSpin_block,liftSpin_block,blockShift_mul,liftSpin_block]
  simp [fiberSpin_mul]
theorem liftSpin_star {n:ℕ} (A:SpinM) : star (liftSpin (n:=n) A)=liftSpin (star A) := by
  rw [liftSpin_block,blockShift_star,liftSpin_block]
  simp [fiberSpin_star]
theorem liftSpin_one {n:ℕ} : liftSpin (n:=n) 1=1 := by
  rw [liftSpin_block]
  simp only [fiberSpin_one]
  exact blockShift_one
theorem liftSpin_neg {n:ℕ} (A:SpinM) : liftSpin (n:=n) (-A)=-liftSpin A := by
  ext i j
  by_cases h : i.1=j.1 ∧ i.2.2=j.2.2 <;> simp [liftSpin,h]

theorem shiftFiber_unitaryL {n:ℕ} [NeZero n] (U:Config n) (μ:Fin 4) (x:Site n) :
    star (shiftFiber U μ x)*shiftFiber U μ x=1 := by
  unfold shiftFiber spinSeam
  split <;> simp [fiberColor_star, fiberColor_mul,adjoint_unitaryL,fiberColor_one]
theorem shiftFiber_unitaryR {n:ℕ} [NeZero n] (U:Config n) (μ:Fin 4) (x:Site n) :
    shiftFiber U μ x*star (shiftFiber U μ x)=1 := by
  unfold shiftFiber spinSeam
  split <;> simp [fiberColor_star, fiberColor_mul,adjoint_unitaryR,fiberColor_one]

theorem actual_shift_unitaryL {n:ℕ} [NeZero n] (U:Config n) (μ:Fin 4) :
    star (shift U μ)*shift U μ=1 := by
  rw [shift_block]
  exact blockShift_unitaryL _ _ (shiftFiber_unitaryL U μ)
theorem actual_shift_unitaryR {n:ℕ} [NeZero n] (U:Config n) (μ:Fin 4) :
    shift U μ*star (shift U μ)=1 := by
  rw [shift_block]
  exact blockShift_unitaryR _ _ (shiftFiber_unitaryR U μ)

theorem liftSpin_shift_commute {n:ℕ} [NeZero n] (A:SpinM) (U:Config n) (μ:Fin 4) :
    Commute (liftSpin A) (shift U μ) := by
  unfold Commute SemiconjBy
  rw [liftSpin_block,shift_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply,shiftFiber,
    mul_smul_comm,smul_mul_assoc,fiber_spin_color_commute]

theorem gamma_star (i:Fin 4) : star (gammaSpin i)=gammaSpin i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [gammaSpin]

theorem gamma_sq (i:Fin 4) : gammaSpin i*gammaSpin i=1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [gammaSpin,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem gamma_cliff (i j:Fin 4) (h:i≠j) :
    gammaSpin i*gammaSpin j=-(gammaSpin j*gammaSpin i) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [gammaSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem grading_star : star gradingSpin=gradingSpin := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gradingSpin]
theorem grading_sq : gradingSpin*gradingSpin=1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gradingSpin,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num
theorem grading_gamma (i:Fin 4) : gradingSpin*gammaSpin i=-(gammaSpin i*gradingSpin) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [gradingSpin,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

def actualWilsonFrame {n:ℕ} [NeZero n] (U:Config n) : WilsonFrame (Slot n) where
  T := shift U
  gamma i := liftSpin (gammaSpin i)
  chir := ActualFiniteSU2OverlapU01.chir
  shiftL := actual_shift_unitaryL U
  shiftR := actual_shift_unitaryR U
  gammaSA i := by rw [liftSpin_star,gamma_star]
  gammaSq i := by rw [liftSpin_mul,gamma_sq,liftSpin_one]
  cliff i j h := by rw [liftSpin_mul,liftSpin_mul,gamma_cliff i j h,liftSpin_neg]
  spins i j := liftSpin_shift_commute (gammaSpin i) U j
  chirSA := by unfold chir; rw [liftSpin_star,grading_star]
  chirSq := by unfold chir; rw [liftSpin_mul,grading_sq,liftSpin_one]
  graded i := by unfold chir; rw [liftSpin_mul,liftSpin_mul,grading_gamma,liftSpin_neg]
  signs i := liftSpin_shift_commute gradingSpin U i

theorem actual_H_literal {n:ℕ} [NeZero n] (U:Config n) :
    (actualWilsonFrame U).H=wilsonH U := rfl

#print axioms actual_shift_unitaryL
#print axioms actual_shift_unitaryR
#print axioms liftSpin_shift_commute
#print axioms actual_H_literal
#print axioms gamma_cliff
#print axioms grading_gamma
#print axioms fiberColor_norm_le
end
end XuGap.ActualU1WilsonFrameU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1WilsonFrameU01.advancePerm_comm
#print axioms XuGap.ActualU1WilsonFrameU01.advance_coord_other
#print axioms XuGap.ActualU1WilsonFrameU01.advance_retreat
#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_block
#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_mul
#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_one
#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_star
#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_sub
#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_mul
#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_neg
#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_one
#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_star
#print axioms XuGap.ActualU1WilsonFrameU01.fiber_spin_color_commute
#print axioms XuGap.ActualU1WilsonFrameU01.gamma_sq
#print axioms XuGap.ActualU1WilsonFrameU01.gamma_star
#print axioms XuGap.ActualU1WilsonFrameU01.grading_sq
#print axioms XuGap.ActualU1WilsonFrameU01.grading_star
#print axioms XuGap.ActualU1WilsonFrameU01.kronecker_star
#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_block
#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_mul
#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_neg
#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_one
#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_star
#print axioms XuGap.ActualU1WilsonFrameU01.seam_other
#print axioms XuGap.ActualU1WilsonFrameU01.shiftFiber_unitaryL
#print axioms XuGap.ActualU1WilsonFrameU01.shiftFiber_unitaryR
#print axioms XuGap.ActualU1WilsonFrameU01.shift_block
