import ChargeLimit.ChannelCentered

/-! The five bare stencils as operators on local fields. The last term differentiates only the curvature. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

lemma two_columns (P Q : Kernel) (x : Tensor ℂ) (z : ℂ) :
    applyTo (P + z • Q) x = applyTo P x + z • applyTo Q x := by
  simp only [applyTo,Pi.add_apply,Pi.smul_apply,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum,smul_comm _ z]

lemma two_inputs (P : Kernel) (x y : Tensor ℂ) (z : ℂ) :
    applyTo P (x + z • y) = applyTo P x + z • applyTo P y := by
  simp only [applyTo,Pi.add_apply,Pi.smul_apply,add_smul,Finset.sum_add_distrib,
    Finset.smul_sum,smul_eq_mul,mul_smul]

def bare (t : ℂ) (c : Bool) (r : Read) (f g : Scalar) (A : Potential) :=
  g 0 • applyTo (combine c (r 0) (r 1)) (tensor (diff t f 0) (field t A 0)) +
  f 0 • (applyTo (combine c (r 2) (r 3)) (productJet t g A) +
    g 0 • r 4 • applyTo (force c) (curl (second t A)))

theorem bare_eval {t : ℂ} (ht : t ≠ 0) (c : Bool) (r : Read) (a b : ℂ) (u v : Covector)
    {F : Form} {H : Tensor ℂ} (hf : Alternates F) (hh : Hessian H) :
    bare t c r (affine a u) (affine b v) (potential F H) =
      symbol (combine c (r 0) (r 1)) (combine c (r 2) (r 3)) (curvaturePart c r)
        a b u v F H := by
  rw [bare,affine_zero,affine_zero,product_jet t ht _ _ hf hh,second_zero ht hh,
    field_zero ht hf hh,show diff t (affine a u) 0 = u from funext (diff_affine ht a u 0),
    two_inputs,symbol,curvaturePart,two_columns]
  simp only [smul_add,mul_smul,add_assoc]

end ChargeLimit.Channel
