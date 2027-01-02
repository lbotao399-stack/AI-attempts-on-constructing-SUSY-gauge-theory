import PowerTrace.Bounds

/-! Adjoints relative to a unitary bilinear form and commuting polynomials preserve the transpose relation. -/
namespace XuGap.PowerTrace
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ)

variable (C : Matrix ι ι ℂ) {A B : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem bilinear_product (a : Aᵀ*C=C*A) (b : Bᵀ*C=C*B) (c : Commute A B) :
    (A*B)ᵀ*C=C*(A*B) := by
  rw [Matrix.transpose_mul,mul_assoc,a,← mul_assoc,b,mul_assoc,c.symm.eq]

theorem bilinear_star (e : star C * C = 1) (a : Aᵀ*C=C*A) :
    (star A)ᵀ*C=C*(star A) := by
  have b := congrArg star a
  rw [star_mul,star_mul,show star Aᵀ = (star A)ᵀ by rfl] at b
  have d := congrArg (fun M => C*M*C) b
  rwa [← mul_assoc C, mul_eq_one_comm.mp e, one_mul,mul_assoc C,mul_assoc,e,mul_one] at d

theorem bilinear (a : Xᵀ*C=C*X) (j : ℕ) :
    (correction X j)ᵀ*C=C*correction X j := by
  induction j with
  | zero => simp [correction]
  | succ j ih =>
    let A := correction X j
    have c : Commute A (1-X) :=
      (Commute.one_right _).sub_right (central X (Commute.refl _) j).symm
    have p : SemiconjBy C A Aᵀ := ih.symm
    have f : ((1-X)*A^4)ᵀ*C = C*((1-X)*A^4) :=
      bilinear_product C (by rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,
        mul_sub,a,mul_one,one_mul]) (by rw [Matrix.transpose_pow]; exact (p.pow_right 4).symm)
          (c.symm.pow_right 4)
    rw [correction]
    apply bilinear_product
    · exact ih
    · rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_one,
        add_mul,smul_mul_assoc,sub_mul,f,mul_add,mul_smul_comm,mul_sub,mul_one,one_mul]
    · have d := Commute.one_right A
      exact d.add_right ((d.sub_right (c.mul_right
        ((Commute.refl A).pow_right 4))).smul_right _)

end

/-! Apply the transpose relations to the physical charge and the square of the original Gram defect. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v
variable (j : ℕ)
local notation "B" => correction (X^2) j

open ActualU2SpinReality ActualU1WilsonFrameU01

theorem charge_unitary : star (charge (n:=n))*charge=1 := by
  rw [charge_eq,star_mul,star_neg,BareBound.star_J,neg_neg,← mul_assoc,
    mul_assoc _ J, mul_neg, J_square,neg_neg,mul_one,actual_chir_star,actual_chir_sq]

include g hm u in
theorem filter_form : Form U G :=
  MassPair.product U (MassPair.product U (MassPair.dirac β U g)
    (MassPair.green_form β U g m hm u)) (MassPair.product U
      (MassPair.massive_form β U g v) (MassPair.green_form β U g m hm u))

include g hm u in
theorem correction_commutes {A : Op n} (a : Form U A) : Commute A B := by
  have f := MassPair.product U (MassPair.dirac β U g) (MassPair.green_form β U g m hm u)
  exact central _ (((Commute.one_right _).sub_right
    ((MassPair.adjoint β U g f a).symm.mul_right (MassPair.commute U a f))).pow_right 2) j

theorem self : star B = B :=
  hermitian _ (by rw [star_pow,MassPair.symmetric]) j

include g hm u in
theorem charge_correction : (B)ᵀ * charge = charge * B := by
  have f := MassPair.product U (MassPair.dirac β U g) (MassPair.green_form β U g m hm u)
  have w := bilinear_product charge (bilinear_star charge charge_unitary f.charge)
    f.charge (MassPair.adjoint β U g f f)
  have p : SemiconjBy charge X (X)ᵀ := by
    unfold deficit
    rw [Matrix.transpose_sub,Matrix.transpose_one]
    rw [SemiconjBy,mul_sub,sub_mul,one_mul,mul_one,w]
  apply bilinear
  rw [Matrix.transpose_pow]
  exact (p.pow_right 2).symm

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.bilinear_product
#print axioms XuGap.PowerTrace.bilinear_star
#print axioms XuGap.PowerTrace.bilinear
#print axioms XuGap.PowerTrace.charge_unitary
#print axioms XuGap.PowerTrace.filter_form
#print axioms XuGap.PowerTrace.correction_commutes
#print axioms XuGap.PowerTrace.self
#print axioms XuGap.PowerTrace.charge_correction
