import ChargeLimit.ChannelRead

/-! Explicit linear isomorphism to the space of tensors in the three allowed slots. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

lemma combine_add (c : Bool) (x y u v : ℂ) :
    combine c (x+u) (y+v) = combine c x y + combine c u v := by
  simp only [combine,add_smul]
  abel

lemma combine_smul (c : Bool) (z x y : ℂ) :
    combine c (z*x) (z*y) = z • combine c x y := by
  simp only [combine,smul_add,mul_smul]

lemma build_add (c : Bool) (r t : Read) :
    build c (r+t) = build c r + build c t := by
  refine Prod.ext (Subtype.ext (combine_add c (r 0) (r 1) (t 0) (t 1)))
    (Prod.ext (Subtype.ext (combine_add c (r 2) (r 3) (t 2) (t 3))) (Subtype.ext ?_))
  change productRule (r+t) • force c = productRule r • force c + productRule t • force c
  rw [← add_smul]
  congr 1
  simp only [productRule,Pi.add_apply]
  abel

lemma build_smul (c : Bool) (z : ℂ) (r : Read) :
    build c (z • r) = z • build c r := by
  refine Prod.ext (Subtype.ext (combine_smul c z (r 0) (r 1)))
    (Prod.ext (Subtype.ext (combine_smul c z (r 2) (r 3))) (Subtype.ext ?_))
  change productRule (z • r) • force c = z • (productRule r • force c)
  rw [smul_smul]
  congr 1
  simp only [productRule,Pi.smul_apply,smul_eq_mul,mul_add,mul_sub]

def readings (c : Bool) : Read ≃ₗ[ℂ] Jet c where
  toFun := build c
  invFun := recover c
  left_inv := recover_build c
  right_inv := build_recover c
  map_add' := build_add c
  map_smul' := build_smul c

end ChargeLimit.Channel
