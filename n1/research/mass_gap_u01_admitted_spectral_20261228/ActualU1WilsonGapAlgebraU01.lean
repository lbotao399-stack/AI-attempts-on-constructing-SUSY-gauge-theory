import XuGap.ActualU1MatrixSpectralU01
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
/-! Port of the exact donor WilsonFrame cross-term algebra to Mathlib 4.19.
Instead of newer matrix order, keep the positive Gram sum and bounded error. -/
namespace XuGap.ActualU1WilsonGapAlgebraU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
open ActualU1MatrixSpectralU01
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev Op (I : Type*) := Matrix I I ℂ

def Switch (A B : Op I) (e:ℝ) := ‖A*B-B*A‖≤e
namespace Switch
variable {A B X Y : Op I} {e f : ℝ}
theorem symm (h : Switch A B e) : Switch B A e := by
  unfold Switch at *
  rwa [norm_sub_rev]
theorem add_left (h : Switch A B e) (g : Switch X B f) : Switch (A+X) B (e+f) := by
  unfold Switch at *
  rw [add_mul,mul_add,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add h g)
theorem neg_left (h : Switch A B e) : Switch (-A) B e := by
  unfold Switch at *
  rw [neg_mul,mul_neg,show -(A*B) - -(B*A)= -(A*B-B*A) by abel,norm_neg]
  exact h
theorem sub_left (h : Switch A B e) (g : Switch X B f) : Switch (A-X) B (e+f) := by
  rw [sub_eq_add_neg]
  exact h.add_left g.neg_left
theorem smul_left (h : Switch A B e) (c:ℂ) : Switch (c • A) B (‖c‖*e) := by
  unfold Switch at *
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,←smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
theorem fromCommute (h : Commute A B) : Switch A B 0 := by simp [Switch,h.eq]
theorem star_left (h : Switch A B e) (haL:star A*A=1) (haR:A*star A=1) :
    Switch (star A) B e := by
  unfold Switch at *
  have hn := unitary_norm A haL
  have hs : ‖star A‖=1 := by rw [norm_star,hn]
  rw [show star A*B-B*star A = star A*(B*A-A*B)*star A by
    rw [mul_sub,sub_mul,←mul_assoc (star A) B A,mul_assoc (star A*B) A (star A),
      haR,mul_one,←mul_assoc (star A) A B,haL,one_mul]]
  exact (norm_mul_le ..).trans (by rw [hs,mul_one]; exact (norm_mul_le ..).trans (by
    rw [hs,one_mul,norm_sub_rev]; exact h))
end Switch

structure WilsonFrame (I : Type*) [Fintype I] [DecidableEq I] where
  T : Fin 4→Op I
  gamma : Fin 4→Op I
  chir : Op I
  shiftL i : star (T i)*T i=1
  shiftR i : T i*star (T i)=1
  gammaSA i : star (gamma i)=gamma i
  gammaSq i : gamma i*gamma i=1
  cliff i j (h:i≠j) : gamma i*gamma j=-(gamma j*gamma i)
  spins i j : Commute (gamma i) (T j)
  chirSA : star chir=chir
  chirSq : chir*chir=1
  graded i : chir*gamma i=-(gamma i*chir)
  signs i : Commute chir (T i)
namespace WilsonFrame
variable (W : WilsonFrame I)
def lap (i : Fin 4) : Op I := 1-(1/2:ℂ) • (W.T i+star (W.T i))
def diff (i : Fin 4) : Op I := (1/2:ℂ) • (W.T i-star (W.T i))
def inc (i : Fin 4) : Op I := W.lap i+W.gamma i*W.diff i
def H0 : Op I := -1+∑ i, W.inc i
def H : Op I := W.chir*W.H0

theorem lap_factor (i) : W.lap i=(1/2:ℂ) • (star (1-W.T i)*(1-W.T i)) := by
  simp only [lap,star_sub,star_one,mul_sub,sub_mul,one_mul,W.shiftL,mul_one]
  module
theorem lap_star (i) : star (W.lap i)=W.lap i := by
  unfold lap
  simp [star_smul,star_sub,star_add,star_star,add_comm]
theorem diff_skew (i) : star (W.diff i)=-W.diff i := by
  unfold diff
  rw [star_smul,star_sub,star_star,show star (1/2:ℂ)=(1/2:ℂ) by norm_num,←smul_neg,neg_sub]
theorem spin_star (i j) : Commute (W.gamma i) (star (W.T j)) := by
  have h := (W.spins i j).star_star
  rwa [W.gammaSA] at h
theorem spin_lap (i j) : Commute (W.gamma i) (W.lap j) :=
  (Commute.one_right _).sub_right (((W.spins i j).add_right (W.spin_star i j)).smul_right _)
theorem spin_diff (i j) : Commute (W.gamma i) (W.diff j) :=
  ((W.spins i j).sub_right (W.spin_star i j)).smul_right _
theorem chir_star (j) : Commute W.chir (star (W.T j)) := by
  have h := (W.signs j).star_star
  rwa [W.chirSA] at h
theorem chir_lap (j) : Commute W.chir (W.lap j) :=
  (Commute.one_right _).sub_right (((W.signs j).add_right (W.chir_star j)).smul_right _)
theorem chir_diff (j) : Commute W.chir (W.diff j) :=
  ((W.signs j).sub_right (W.chir_star j)).smul_right _
theorem star_inc (i) : star (W.inc i)=W.lap i-W.gamma i*W.diff i := by
  simp only [inc,star_add,W.lap_star,star_mul,W.gammaSA,W.diff_skew,mul_neg,neg_mul,
    (W.spin_diff i i).eq,sub_eq_add_neg]
theorem star_inc_mul_chir (i) : star (W.inc i)*W.chir=W.chir*W.inc i := by
  rw [W.star_inc,inc,sub_mul,mul_add,(W.chir_lap i).eq,mul_assoc (W.gamma i),
    ←(W.chir_diff i).eq,←mul_assoc W.chir,W.graded]
  simp [neg_mul,mul_assoc,sub_eq_add_neg]
theorem star_H0 : star W.H0*W.chir=W.chir*W.H0 := by
  simp only [H0,star_add,star_neg,star_one,add_mul,mul_add,Matrix.sum_mul,
    Matrix.mul_sum,mul_neg,neg_mul,mul_one,one_mul,star_sum,W.star_inc_mul_chir]
theorem H_star : star W.H=W.H := by
  rw [H,star_mul,W.chirSA,W.star_H0]
theorem H_square : W.H*W.H=star W.H0*W.H0 := by
  conv_lhs => lhs; rw [←W.H_star]
  unfold H; rw [star_mul,W.chirSA,mul_assoc,←mul_assoc W.chir,W.chirSq,one_mul]

theorem lap_diff (i) : Commute (W.lap i) (W.diff i) := by
  have h : Commute (W.T i) (star (W.T i)) := (W.shiftR i).trans (W.shiftL i).symm
  exact ((Commute.one_left _).sub_left (((Commute.refl _).add_left h.symm).smul_left _)).sub_right
    ((Commute.one_left _).sub_left ((h.add_left (Commute.refl _)).smul_left _)) |>.smul_right _
theorem lap_diff_sq (i) : W.lap i*W.lap i-W.diff i*W.diff i=W.lap i+W.lap i := by
  simp only [lap,diff,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,add_mul,mul_add,
    mul_sub,sub_mul,one_mul,mul_one,W.shiftL,W.shiftR]
  module
theorem self_inc (i) : star (W.inc i)*W.inc i=star (W.inc i)+W.inc i := by
  have h : Commute (W.lap i) (W.gamma i*W.diff i) :=
    (W.spin_lap i i).symm.mul_right (W.lap_diff i)
  have hc : W.gamma i*W.diff i*(W.gamma i*W.diff i)=W.diff i*W.diff i := by
    rw [←mul_assoc,mul_assoc (W.gamma i),←(W.spin_diff i i).eq,←mul_assoc,W.gammaSq,one_mul]
  rw [W.star_inc,inc,sub_mul,mul_add,mul_add,h.eq,hc]
  rw [show W.lap i*W.lap i=W.lap i+W.lap i+W.diff i*W.diff i from
    sub_eq_iff_eq_add.mp (W.lap_diff_sq i)]
  abel

theorem gamma_norm (i) : ‖W.gamma i‖=1 :=
  unitary_norm _ (by rw [W.gammaSA,W.gammaSq])
theorem shift_norm (i) : ‖W.T i‖=1 := unitary_norm _ (W.shiftL i)
theorem lap_norm (i) : ‖W.lap i‖≤2 := by
  unfold lap
  apply (norm_sub_le ..).trans
  rw [norm_one,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  linarith [norm_add_le (W.T i) (star (W.T i)),W.shift_norm i,norm_star (W.T i)]

variable {i j : Fin 4} {A : Op I} {e : ℝ}
theorem half_step (e : ℝ) : ‖(1/2:ℂ)‖*(e+e)=e := by
  rw [show ‖(1/2:ℂ)‖=1/2 by norm_num]
  ring
theorem lap_switch (h : Switch (W.T i) A e) : Switch (W.lap i) A e := by
  have he := (Switch.fromCommute (Commute.one_left A)).sub_left
    ((h.add_left (h.star_left (W.shiftL i) (W.shiftR i))).smul_left (1/2))
  rw [zero_add,half_step] at he
  exact he
theorem diff_switch (h : Switch (W.T i) A e) : Switch (W.diff i) A e := by
  have he := (h.sub_left (h.star_left (W.shiftL i) (W.shiftR i))).smul_left (1/2)
  rw [half_step] at he
  exact he

def crossGram (i j : Fin 4) : Op I := star (1-W.T i)*W.lap j*(1-W.T i)
def crossTerm (i j : Fin 4) : Op I := star (W.inc i)*W.inc j+star (W.inc j)*W.inc i

theorem crossGram_psd (i j) : (W.crossGram i j).PosSemidef := by
  unfold crossGram
  rw [W.lap_factor]
  let B := (1-W.T j)*(1-W.T i)
  have h : star (1-W.T i)*((1/2:ℂ) • (star (1-W.T j)*(1-W.T j)))*(1-W.T i)=
      star ((Real.sqrt (1/2:ℝ):ℂ) • B)*((Real.sqrt (1/2:ℝ):ℂ) • B) := by
    simp only [B,star_smul,star_mul,star_star,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
    have hc : (Real.sqrt (1/2:ℝ):ℂ)*star (Real.sqrt (1/2:ℝ):ℂ)=(1/2:ℂ) := by
      rw [show star (Real.sqrt (1/2:ℝ):ℂ)=(Real.sqrt (1/2:ℝ):ℂ) by simp]
      have hr : Real.sqrt (1/2:ℝ)*Real.sqrt (1/2:ℝ)=1/2 := by
        rw [←pow_two,Real.sq_sqrt (by norm_num)]
      rw [←Complex.ofReal_mul,hr]
      norm_num
    rw [hc]
    simp only [mul_assoc]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem crossGram_norm (i j) : ‖W.crossGram i j‖≤8 := by
  unfold crossGram
  have hA : ‖(1:Op I)-W.T i‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one,W.shift_norm]; norm_num)
  have hL := W.lap_norm j
  calc
    _ ≤ ‖star (1-W.T i)*W.lap j‖*‖(1:Op I)-W.T i‖ := norm_mul_le _ _
    _ ≤ (2*2)*2 := by
      apply mul_le_mul _ hA (norm_nonneg _) (by norm_num)
      apply (norm_mul_le _ _).trans
      rw [norm_star]
      exact mul_le_mul hA hL (norm_nonneg _) (by norm_num)
    _ = 8 := by norm_num

theorem lap_pair_err (hw : Switch (W.T i) (W.T j) e) :
    ‖W.lap i*W.lap j+W.lap j*W.lap i-W.crossGram i j‖≤e+e := by
  let A := 1-W.T i
  let L := W.lap j
  let X := W.lap i*L-(1/2:ℂ) • (star A*L*A)
  have hlt : Switch (W.T i) L e := (W.lap_switch hw.symm).symm
  have hs : Switch A L e := by
    have he := (Switch.fromCommute (Commute.one_left L)).sub_left hlt
    rwa [zero_add] at he
  have hb : ‖A‖≤2 := (norm_sub_le (1:Op I) (W.T i)).trans (by rw [norm_one,W.shift_norm]; norm_num)
  have hxb : ‖X‖≤e := by
    rw [show X=(1/2:ℂ) • (star A*(A*L-L*A)) by
      dsimp only [X]
      rw [W.lap_factor i,Algebra.smul_mul_assoc,←smul_sub]
      congr 1
      change star A*A*L-star A*L*A=_
      rw [mul_sub (star A) (A*L) (L*A),mul_assoc,mul_assoc]]
    calc
      _ ≤ ‖(1/2:ℂ)‖*(2*e) := by
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans ?_) (norm_nonneg _)
        rw [norm_star]
        exact mul_le_mul hb hs (norm_nonneg _) (by norm_num)
      _ = e := by rw [two_mul,half_step]
  have ha : star (star A*L*A)=star A*L*A := by simp [L,star_mul,W.lap_star,mul_assoc]
  change ‖W.lap i*L+L*W.lap i-star A*L*A‖≤_
  rw [show W.lap i*L+L*W.lap i-star A*L*A=X+star X by
    rw [show star X=L*W.lap i-(1/2:ℂ) • (star A*L*A) by
      unfold X
      rw [star_sub,star_mul,W.lap_star,star_smul,ha]
      simp [L,W.lap_star]]
    dsimp only [X]; module]
  exact (norm_add_le ..).trans (add_le_add hxb (by rwa [norm_star]))

theorem cross_error (hne : i≠j) (hw : Switch (W.T i) (W.T j) e) :
    ‖W.crossTerm i j-W.crossGram i j‖≤5*e := by
  let V := W.lap i*W.lap j+W.lap j*W.lap i-W.crossGram i j
  let P := W.gamma j*(W.lap i*W.diff j-W.diff j*W.lap i)
  let Q := W.gamma i*(W.lap j*W.diff i-W.diff i*W.lap j)
  let R := W.gamma i*W.gamma j*(W.diff i*W.diff j-W.diff j*W.diff i)
  have ht (i j) : W.lap i*(W.gamma j*W.diff j)=W.gamma j*(W.lap i*W.diff j) := by
    rw [←mul_assoc,←(W.spin_lap j i).eq,mul_assoc]
  have hd (i j) : W.gamma i*W.diff i*(W.gamma j*W.diff j)=
      W.gamma i*W.gamma j*(W.diff i*W.diff j) := by
    rw [←mul_assoc,mul_assoc (W.gamma i),←(W.spin_diff j i).eq]
    simp only [mul_assoc]
  rw [show W.crossTerm i j-W.crossGram i j=V+P+Q-R by
    simp only [crossTerm,W.star_inc]
    simp only [V,P,Q,R,inc,mul_add,sub_mul,ht i j,ht j i,hd i j,hd j i,
      W.cliff j i hne.symm,neg_mul,mul_sub,mul_assoc]
    abel]
  have hg {a:Fin 4} {Z:Op I} {c:ℝ} (h:‖Z‖≤c) : ‖W.gamma a*Z‖≤c :=
    (norm_mul_le ..).trans (by rw [W.gamma_norm,one_mul]; exact h)
  have hv : ‖V‖≤e+e := W.lap_pair_err hw
  have hp : ‖P‖≤e := hg (W.lap_switch (W.diff_switch hw.symm).symm)
  have hq : ‖Q‖≤e := hg (W.lap_switch (W.diff_switch hw).symm)
  have hr : ‖R‖≤e := by rw [show R=W.gamma i*(W.gamma j*_) from mul_assoc ..]; exact hg (hg (W.diff_switch (W.diff_switch hw.symm).symm))
  calc
    _ ≤ e+e+e+e+e := (norm_sub_le ..).trans (add_le_add
      ((norm_add_le ..).trans <| add_le_add ((norm_add_le ..).trans <| add_le_add hv hp) hq) hr)
    _ = _ := by ring

def gramSum : Op I := W.crossGram 0 1+W.crossGram 0 2+W.crossGram 0 3+
  W.crossGram 1 2+W.crossGram 1 3+W.crossGram 2 3

theorem gramSum_psd : W.gramSum.PosSemidef := by
  unfold gramSum
  exact (((((W.crossGram_psd 0 1).add (W.crossGram_psd 0 2)).add (W.crossGram_psd 0 3)).add
    (W.crossGram_psd 1 2)).add (W.crossGram_psd 1 3)).add (W.crossGram_psd 2 3)

theorem gramSum_norm : ‖W.gramSum‖≤48 := by
  unfold gramSum
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (W.crossGram_norm 0 1) (W.crossGram_norm 0 2)))
          (W.crossGram_norm 0 3))) (W.crossGram_norm 1 2))) (W.crossGram_norm 1 3))) (W.crossGram_norm 2 3))
  norm_num at h
  exact h

theorem H_square_cross : W.H^2=1+(W.crossTerm 0 1+W.crossTerm 0 2+W.crossTerm 0 3+
    W.crossTerm 1 2+W.crossTerm 1 3+W.crossTerm 2 3) := by
  rw [sq,W.H_square]
  simp only [H0,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    star_add,star_neg,star_one,add_mul,mul_add,mul_one,one_mul,neg_mul,mul_neg,W.self_inc,
    crossTerm,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,show ((2:Fin 3).succ)=3 by decide]
  abel

theorem H_square_error (hw : ∀ i j:Fin 4, i<j→Switch (W.T i) (W.T j) e) :
    ‖W.H^2-1-W.gramSum‖≤30*e := by
  rw [W.H_square_cross,add_sub_cancel_left]
  have h (i j:Fin 4) (hne:i<j) := W.cross_error hne.ne (hw i j hne)
  rw [show (W.crossTerm 0 1+W.crossTerm 0 2+W.crossTerm 0 3+
    W.crossTerm 1 2+W.crossTerm 1 3+W.crossTerm 2 3)-W.gramSum =
    (W.crossTerm 0 1-W.crossGram 0 1)+(W.crossTerm 0 2-W.crossGram 0 2)+
    (W.crossTerm 0 3-W.crossGram 0 3)+(W.crossTerm 1 2-W.crossGram 1 2)+
    (W.crossTerm 1 3-W.crossGram 1 3)+(W.crossTerm 2 3-W.crossGram 2 3) by unfold gramSum; abel]
  have hb := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (h 0 1 (by decide)) (h 0 2 (by decide))))
          (h 0 3 (by decide)))) (h 1 2 (by decide)))) (h 1 3 (by decide)))) (h 2 3 (by decide)))
  exact hb.trans (by ring_nf; exact le_rfl)

#print axioms H_star
#print axioms cross_error
#print axioms crossGram_psd
#print axioms gramSum_psd
#print axioms gramSum_norm
#print axioms H_square_error
end WilsonFrame
end
end XuGap.ActualU1WilsonGapAlgebraU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.add_left
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.fromCommute
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.neg_left
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.smul_left
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.star_left
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.sub_left
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.symm
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.H_square
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.H_square_cross
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.chir_diff
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.chir_lap
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.chir_star
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.crossGram_norm
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.diff_skew
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.diff_switch
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.gamma_norm
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.half_step
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_diff
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_diff_sq
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_factor
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_norm
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_pair_err
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_star
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_switch
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.self_inc
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.shift_norm
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.spin_diff
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.spin_lap
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.spin_star
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.star_H0
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.star_inc
#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.star_inc_mul_chir
