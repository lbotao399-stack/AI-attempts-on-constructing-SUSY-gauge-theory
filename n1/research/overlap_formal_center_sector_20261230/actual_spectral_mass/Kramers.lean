import Coefficients

/-! The Pauli-frame Majorana charge gives an antiunitary partner of
a mode, including modes at zero. All variables here are on the full
fine lattice and use the same signed shifts as the half-overlap. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {N : Side}

theorem kramers_real (N : Side) : cc (realCharge N) = realCharge N := by
  have g : cc grading = grading := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [grading]
  simp only [realCharge,cc_neg,op_cc_kron,cc_one,cc_mul,spinJ_real,g]

theorem kramers_skew (N : Side) : (realCharge N)ᵀ = -realCharge N := by
  let U := (1 : Bkg N)
  have h := majoranaChargeSkew (chargeSkew N) (gamma_inter U)
  rw [← axes_charge U]
  have s := congruence_skew (fieldU N axes).valᵀ (actualCharge U) h
  rwa [Matrix.transpose_transpose] at s

theorem kramers_unitary (N : Side) : realCharge N ∈ unitary (Op (Model N)) := by
  have g : grading ∈ unitary (Op SpinIdx) := by
    constructor <;> rw [gradingAdj.star_eq,gradingOne]
  have h := Matrix.kronecker_mem_unitary ((unitary _).mul_mem spinJ_unitary g)
    (unitary (Op Slot)).one_mem
  have hu := Matrix.kronecker_mem_unitary (unitary (Op (Site N))).one_mem h
  constructor
  · rw [realCharge,star_neg,neg_mul_neg]
    exact hu.1
  · rw [realCharge,star_neg,neg_mul_neg]
    exact hu.2

theorem kramers_sq (N : Side) : realCharge N * realCharge N = -1 := by
  have s : star (realCharge N) = -realCharge N := by
    have e := congrArg Matrix.transpose (kramers_real N)
    rw [cc,Matrix.transpose_transpose,kramers_skew] at e
    exact e
  have u := (kramers_unitary N).1
  rw [s,neg_mul] at u
  apply neg_inj.mp
  rw [neg_neg]
  exact u

theorem kramers_cc_sq (N : Side) : realCharge N * cc (realCharge N) = -1 := by
  rw [kramers_real,kramers_sq]

theorem kramers_product (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (realCharge N * (rotated axes U).overlap)ᵀ =
      -(realCharge N * (rotated axes U).overlap) := by
  have t := congruence_skew (fieldU N axes).valᵀ _ (actual_skew U h)
  rw [Matrix.transpose_transpose] at t
  have eq : (fieldU N axes).valᵀ * (actualCharge U * (physicalFrame U).overlap) *
      (fieldU N axes).val = realCharge N * (rotated axes U).overlap := by
    simpa using mass_congr axes axes_pair U h 0
  rwa [eq] at t

theorem kramers_selfdual (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (rotated axes U).overlapᵀ * realCharge N = realCharge N * (rotated axes U).overlap := by
  have e := kramers_product U h
  rw [Matrix.transpose_mul,kramers_skew,mul_neg,neg_inj] at e
  exact e

theorem kramers_inter (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    realCharge N * cc (star (rotated axes U).overlap) =
      (rotated axes U).overlap * realCharge N := by
  let C := realCharge N
  have e := congrArg (fun X : Op (Model N) => C * X * C) (kramers_selfdual U h)
  dsimp only [C] at e
  rw [← mul_assoc, mul_assoc _ (realCharge N), kramers_sq, mul_neg_one,
      ← mul_assoc (realCharge N) (realCharge N), kramers_sq,neg_one_mul,neg_mul,neg_inj] at e
  rw [cc,star_star]
  exact e

theorem kramers_inter_star (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    realCharge N * cc (rotated axes U).overlap =
      star (rotated axes U).overlap * realCharge N := by
  have e := congrArg cc (kramers_selfdual U h)
  rw [cc_mul,cc_mul,kramers_real] at e
  have st (X : Op (Model N)) : cc Xᵀ = star X := by ext; rfl
  rw [st] at e
  exact e.symm

def partner (v : Model N → ℂ) := realCharge N *ᵥ star v

theorem partner_add (v w : Model N → ℂ) : partner (v+w) = partner v + partner w := by
  rw [partner,star_add,Matrix.mulVec_add]
  rfl

theorem partner_smul (a : ℂ) (v : Model N → ℂ) :
    partner (a • v) = star a • partner v := by
  rw [partner,star_smul,Matrix.mulVec_smul]
  rfl

theorem partner_square (v : Model N → ℂ) : partner (partner v) = -v := by
  rw [partner,partner,Matrix.star_mulVec,star_star,← Matrix.mulVec_transpose,
    ← Matrix.star_eq_conjTranspose,← cc,Matrix.mulVec_mulVec,kramers_cc_sq,
    Matrix.neg_mulVec,Matrix.one_mulVec]

theorem partner_inner (v w : Model N → ℂ) :
    star (partner v) ⬝ᵥ partner w = star (star v ⬝ᵥ w) := by
  rw [partner,partner,Matrix.star_mulVec,star_star,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,← Matrix.star_eq_conjTranspose,(kramers_unitary N).1,Matrix.vecMul_one,
    dotProduct_comm, Matrix.star_dotProduct]

theorem partner_orthogonal (v : Model N → ℂ) : star v ⬝ᵥ partner v = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  conv_lhs =>
    rw [partner,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,kramers_skew,
        Matrix.neg_mulVec,neg_dotProduct,dotProduct_comm]
  rfl

theorem partner_independent (v : Model N → ℂ) (hv : v ≠ 0) :
    LinearIndependent ℂ ![v,partner v] := by
  apply (LinearIndependent.pair_iff' hv).mpr
  intro a e
  have ho := partner_orthogonal v
  rw [← e,dotProduct_smul,smul_eq_mul] at ho
  have hz := (mul_eq_zero.mp ho).resolve_right (mt dotProduct_star_self_eq_zero.mp hv)
  rw [hz,zero_smul] at e
  apply hv
  have t := partner_square v
  rw [← e,partner,star_zero,Matrix.mulVec_zero] at t
  exact neg_eq_zero.mp t.symm

theorem partner_action (D E : Op (Model N)) (he : realCharge N * cc E = D * realCharge N)
    (v : Model N → ℂ) : D *ᵥ partner v = partner (E *ᵥ v) := by
  rw [partner,partner,Matrix.star_mulVec,← Matrix.mulVec_transpose,
      ← Matrix.star_eq_conjTranspose,← cc,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]

/-- On a joint mode for D and its adjoint the partner has the same
complex eigenvalue. This includes real eigenvalues and the kernel. -/
theorem kramers_mode (U : Bkg N) (h : PlaqBound matter U (1/60))
    (v : Model N → ℂ) (z : ℂ) (ev : (rotated axes U).overlap *ᵥ v = z • v)
    (es : star (rotated axes U).overlap *ᵥ v = star z • v) :
    (rotated axes U).overlap *ᵥ partner v = z • partner v ∧
    star (rotated axes U).overlap *ᵥ partner v = star z • partner v := by
  rw [partner_action _ _ (kramers_inter U h),partner_action _ _ (kramers_inter_star U h),
    ev,es,partner_smul,partner_smul,star_star]
  exact ⟨rfl,rfl⟩

#print axioms kramers_real
#print axioms kramers_skew
#print axioms kramers_unitary
#print axioms kramers_sq
#print axioms kramers_cc_sq
#print axioms kramers_product
#print axioms kramers_selfdual
#print axioms kramers_inter
#print axioms kramers_inter_star
#print axioms partner_add
#print axioms partner_smul
#print axioms partner_square
#print axioms partner_inner
#print axioms partner_orthogonal
#print axioms partner_independent
#print axioms partner_action
#print axioms kramers_mode

end Actual1655.Spectral
