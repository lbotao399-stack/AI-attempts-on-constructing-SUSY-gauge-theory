import Paper.Vary
import ChargeLimit.ChannelCubicZero

/-! Infinitesimal adjoint action in the actual color convention of the article. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Channel.Color
abbrev C := Fin 3
abbrev Rep := Matrix C C ℂ
variable {i j k a b c : C}

def gen (a : C) := Paper.ad (I • pauli a)

def plane (i j : C) : Rep :=
  Matrix.single i j 1 - Matrix.single j i 1

lemma gen₀ : gen 0 = (2:ℂ) • plane 1 2 := by
  rw [show (2 : C) = ⟨2, by decide⟩ from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gen,Paper.ad,pauli,plane,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.single_apply]
  ring_nf
  simp

lemma gen₁ : gen 1 = (2:ℂ) • plane 2 0 := by
  rw [show (2 : C) = ⟨2, by decide⟩ from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gen,Paper.ad,pauli,plane,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.single_apply]

lemma gen₂ : gen 2 = (2:ℂ) • plane 0 1 := by
  rw [show (2 : C) = ⟨2, by decide⟩ from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gen,Paper.ad,pauli,plane,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.single_apply]
  ring_nf
  simp

theorem differentiated (a i j : C) :
    HasDerivAt (fun t => Paper.adjoint (arc a t) i j) (gen a i j) 0 :=
  adjoint_deriv (arc_zero a) (fun i j => by simpa using arc_deriv a i j) i j

lemma plane_reverse (i j : C) : plane j i = -plane i j := by
  rw [plane,plane,neg_sub]

theorem generators (V : Submodule ℂ Rep) (h : ∀ a, gen a ∈ V) (i j : C) :
    plane i j ∈ V := by
  have hh {a i j : C} (e : gen a = (2:ℂ) • plane i j) : plane i j ∈ V := by
    have he := V.smul_mem (1/2:ℂ) (h a)
    rw [e,smul_smul] at he
    norm_num at he
    exact he
  have reverse {i j : C} (hn : plane i j ∈ V) : plane j i ∈ V := by
    rw [plane_reverse]
    exact V.neg_mem hn
  have diag (i : C) : plane i i ∈ V := by rw [plane,sub_self]; exact V.zero_mem
  fin_cases i <;> fin_cases j <;>
    first | exact hh gen₀ | exact hh gen₁ | exact hh gen₂ |
      exact reverse (hh gen₀) | exact reverse (hh gen₁) | exact reverse (hh gen₂) |
      exact diag _

end ChargeLimit.Channel.Color
