import XuGap.WardTaperCompression

/-!
# An exact split with a nonnegative contact remainder
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

def base (R O : Matrix I I ℂ) := 1-R*O
def raised (R L O : Matrix I I ℂ) := base (R-L*L) O
def circle (O : Matrix I I ℂ) := Oᴴ+O = Oᴴ*O+Oᴴ*O

omit [DecidableEq I] in
theorem on_columns {O : Matrix I I ℂ} (ho : circle O) (W : Matrix I I ℂ) :
    (O*W)ᴴ*W + Wᴴ*(O*W) = (O*W)ᴴ*(O*W)+(O*W)ᴴ*(O*W) := by
  have h := congrArg (fun X => Wᴴ*X*W) ho
  simp only [Matrix.conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] at h ⊢
  exact h

theorem balance {S L U W D : Matrix I I ℂ} (hl : Lᴴ=L)
    (hw : W = L*D+(1-Sᴴ*S-L*L)*U)
    (ho : Uᴴ*W + Wᴴ*U = Uᴴ*U+Uᴴ*U) :
    (D-L*U)ᴴ*(D-L*U) + (L*U)ᴴ*(L*U) +
      ((S*U)ᴴ*(S*U)+(S*U)ᴴ*(S*U)) = Dᴴ*D := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr ho.symm)
  rw [hw]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,hl]
  noncomm_ring

theorem split {R S L O W D : Matrix I I ℂ} (ho : circle O) (hl : Lᴴ=L)
    (hr : R=1-Sᴴ*S) (he : raised R L O * W = L*D) :
    (D-L*(O*W))ᴴ*(D-L*(O*W)) + (L*(O*W))ᴴ*(L*(O*W)) +
      ((S*(O*W))ᴴ*(S*(O*W))+(S*(O*W))ᴴ*(S*(O*W))) = Dᴴ*D := by
  rw [raised,base,Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,hr] at he
  exact balance hl (sub_eq_iff_eq_add.mp he) (on_columns ho W)

#print axioms XuGap.WardTaper.base
#print axioms XuGap.WardTaper.raised
#print axioms XuGap.WardTaper.circle
#print axioms XuGap.WardTaper.on_columns
#print axioms XuGap.WardTaper.balance
#print axioms XuGap.WardTaper.split

end XuGap.WardTaper
