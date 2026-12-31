import ChargeLimit.ChannelProduct

/-! On affine inputs the centered product rule is exact. This identifies the two total derivatives. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

abbrev Scalar := Covector → ℂ

def Midpoint (t : ℂ) (f : Scalar) :=
  ∀ μ : Fin 4, f (t • e μ) + f (-(t • e μ)) = 2 * f 0

lemma affine_mid (t a : ℂ) (u : Covector) : Midpoint t (affine a u) := by
  intro μ
  simp only [affine,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
    Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  ring

lemma potential_mid (t : ℂ) (ht : t ≠ 0) (F : Form) {H : Tensor ℂ}
    (hh : Hessian H) (r s : Fin 4) :
    Midpoint t (fun x => field t (potential F H) x r s) := by
  intro μ
  simp only [field,diff_potential ht hh]
  rw [sub_add_sub_comm,affine_mid _ _ _ μ,affine_mid _ _ _ μ,mul_sub]

theorem centered_mul {t : ℂ} {f g : Scalar} (hf : Midpoint t f) (hg : Midpoint t g)
    (μ : Fin 4) :
    diff t (fun x => f x * g x) 0 μ =
    diff t f 0 μ * g 0 + f 0 * diff t g 0 μ := by
  have ha := hf μ
  have hb := hg μ
  simp only [diff,zero_add,zero_sub,div_eq_mul_inv]
  rw [show f (-(t • e μ)) = 2 * f 0 - f (t • e μ) from
        eq_sub_of_add_eq' ha,
      show g (-(t • e μ)) = 2 * g 0 - g (t • e μ) from
        eq_sub_of_add_eq' hb]
  ring

def productJet (t : ℂ) (g : Scalar) (A : Potential) : Tensor ℂ :=
  fun μ r s => diff t (fun x => g x * field t A x r s) 0 μ

lemma product_jet (t : ℂ) (ht : t ≠ 0) (b : ℂ) (v : Covector) {F : Form} {H : Tensor ℂ}
    (hf : Alternates F) (hh : Hessian H) :
    productJet t (affine b v) (potential F H) = tensor v F + b • curl H := by
  funext μ r s
  rw [productJet,centered_mul (affine_mid _ _ _) (potential_mid t ht _ hh r s),
    diff_affine ht,field_zero ht hf hh,affine_zero,← curl_second,second_zero ht hh]
  rfl

end ChargeLimit.Channel
