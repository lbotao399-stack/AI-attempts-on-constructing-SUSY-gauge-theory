import ChargeLimit.ChannelPivot

/-! Centered periodic summation by parts fixes the sign of the two surviving coordinates. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {N : ℕ+}

abbrev FieldTable (N : ℕ+) := Fin 4 → Lattice N → ℂ

def central (f : Lattice N → ℂ) : FieldTable N :=
  fun μ x => (f (x + unitStep μ) - f (x - unitStep μ)) / 2

lemma central_parts (f g : Lattice N → ℂ) (μ : Fin 4) :
    (∑ x, f x * central g μ x) = -∑ x, central f μ x * g x := by
  have he (u : Lattice N) :
      (∑ x, f x * g (x+u)) = ∑ x, f (x-u) * g x := by
    rw [← Equiv.sum_comp (Equiv.addRight u) (fun x => f (x-u) * g x)]
    simp
  simp only [central,mul_div_assoc',div_mul_eq_mul_div,mul_sub,sub_mul,
    ← Finset.sum_div,Finset.sum_sub_distrib]
  rw [he,show (∑ x, f x * g (x - unitStep μ)) = ∑ x, f (x+unitStep μ) * g x from
    by simpa only [sub_neg_eq_add,← sub_eq_add_neg] using he (-unitStep μ)]
  ring

def weighted (f g : FieldTable N) := ∑ μ, ∑ x, f μ x * g μ x
def transfer (f : Lattice N → ℂ) (J : FieldTable N) :=
  ∑ μ, ∑ x, f x * central (J μ) μ x

theorem transfer_eq (f : Lattice N → ℂ) (J : FieldTable N) :
    transfer f J = -weighted (central f) J := by
  simp only [transfer,weighted,central_parts,Finset.sum_neg_distrib]

def primary (r : Read) := r 2 - r 0
def secondary (r : Read) := r 3 - r 1

def residual (f : Lattice N → ℂ) (d J : FieldTable N) :=
  weighted (d - central f) J

lemma split_profile (f : Lattice N → ℂ) (d J : FieldTable N) :
    weighted d J = residual f d J - transfer f J := by
  simp only [residual,transfer_eq,weighted,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
    sub_neg_eq_add,sub_add_cancel]

end ChargeLimit.Channel
