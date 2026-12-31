import ChargeLimit.ChannelSymbol

/-! Affine tests and the centered difference of a homogeneous quadratic form at arbitrary nonzero spacing. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def affine (a : ℂ) (u : Covector) (x : Covector) := a + ∑ i, u i * x i
def bil (B : Form) (x y : Covector) := ∑ i, ∑ j, B i j * x i * y j
def diff (t : ℂ) (f : Covector → ℂ) (x : Covector) (μ : Fin 4) :=
  (f (x + t • e μ) - f (x - t • e μ)) / (2*t)

lemma affine_zero (a : ℂ) (u : Covector) : affine a u 0 = a := by simp [affine]

lemma diff_affine {t : ℂ} (ht : t ≠ 0) (a : ℂ) (u x : Covector) (μ : Fin 4) :
    diff t (affine a u) x μ = u μ := by
  simp [diff,affine,e,mul_ite,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  field_simp
  ring

lemma bil_difference (B : Form) (x y : Covector) :
    bil B (x+y) (x+y) - bil B (x-y) (x-y) = 2 * (bil B x y + bil B y x) := by
  simp only [bil,Pi.add_apply,Pi.sub_apply,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma bil_flip (B : Form) (h : ∀ i j, B i j = B j i) (x y : Covector) :
    bil B x y = bil B y x := by
  rw [bil,Finset.sum_comm,bil]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i,mul_right_comm]

lemma bil_axis (B : Form) (t : ℂ) (μ : Fin 4) (x : Covector) :
    bil B (t • e μ) x = t * ∑ j, B μ j * x j := by
  simp [bil,e,mul_ite,Finset.mul_sum,mul_left_comm,mul_comm]

end ChargeLimit.Channel
