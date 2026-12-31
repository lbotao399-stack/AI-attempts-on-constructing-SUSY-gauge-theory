import Paper.Step02
import YM.CF.Lattice.Cliff

/-! The article's hermitian Euclidean matrices and their two
output projections. False selects components 0,1 and true 2,3. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

lemma square (i : Fin 4) : gamma i * gamma i = 1 := YM.CF.gammaOne i

lemma skew (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) :=
  YM.CF.gammaSwap i j h

lemma five (i : Fin 4) : gammaFive * gamma i = -(gamma i * gammaFive) :=
  YM.CF.gradingSwap i

def side : Fin 4 → Bool := ![false,false,true,true]
def pivot (c : Bool) : Fin 4 := if c then 2 else 0
def mask (c : Bool) (i : Fin 4) : ℂ := if side i = c then 1 else 0
def proj (c : Bool) : Mat := diagonal (mask c)

lemma pivot_side (c : Bool) : side (pivot c) = c := by cases c <;> rfl

lemma pivot_one (c : Bool) : proj c (pivot c) (pivot c) = 1 := by
  simp [proj,mask,pivot_side]

lemma proj_ne (c : Bool) : proj c ≠ 0 := by
  intro h
  have v := pivot_one c
  rw [h,Matrix.zero_apply] at v
  exact zero_ne_one v

lemma proj_square (c : Bool) : proj c * proj c = proj c := by
  rw [proj,diagonal_mul_diagonal]
  congr 1
  funext i
  simp [mask]

def phase (c : Bool) : ℂ := if c then -1 else 1

lemma proj_five (c : Bool) :
    proj c = (1/2:ℂ) • (1 + phase c • gammaFive) := by
  ext i j
  cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [proj,diagonal_apply,mask,side,phase,one_apply,gammaFive]

lemma proj_slide (c : Bool) (i : Fin 4) : proj c * gamma i = gamma i * proj (!c) := by
  have hn : phase (!c) = -phase c := by cases c <;> simp [phase]
  simp only [proj_five,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.one_mul,five,hn,neg_smul,smul_neg,mul_neg]

lemma proj_even (c : Bool) (i j : Fin 4) :
    proj c * (gamma i * gamma j) = gamma i * gamma j * proj c := by
  rw [← Matrix.mul_assoc,proj_slide,Matrix.mul_assoc,proj_slide,Bool.not_not,
    Matrix.mul_assoc]

end ChargeLimit.Cube
