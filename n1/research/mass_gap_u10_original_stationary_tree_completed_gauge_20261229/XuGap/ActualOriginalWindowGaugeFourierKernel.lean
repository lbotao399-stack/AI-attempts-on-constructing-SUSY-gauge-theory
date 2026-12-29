import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace XuGap
noncomputable section
/-- Exact finite-dimensional Fourier curl kernel at a nonzero
gradient symbol: the original discrete gradient with its actual
momentum symbol p spans the kernel, not a chosen transverse proxy. -/
theorem actualWindowGaugeFourierKernel (p u:Fin 4→ℂ) (hp:p≠0)
    (hcurl:∀ i j,p i*u j-p j*u i=0):
    ∃ t:ℂ,∀ i,u i=t*p i:=by
  have h:∃ k,p k≠0:=by
    by_contra! hh
    apply hp
    funext i
    exact hh i
  obtain ⟨k,hk⟩:=h
  refine ⟨u k/p k,?_⟩
  intro i
  have he:=sub_eq_zero.mp (hcurl k i)
  field_simp [hk]
  rw [mul_comm (u i),he,mul_comm]
/-- The canonical scalar recovered from the actual Fourier curl-null
vector is the same unique gradient coefficient across all components. -/
theorem actualWindowGaugeFourierKernel_unique (p:Fin 4→ℂ) (hp:p≠0)
    (s t:ℂ) (h:∀ i,s*p i=t*p i):s=t:=by
  have he:∃ k,p k≠0:=by
    by_contra! hh
    apply hp
    funext i
    exact hh i
  obtain ⟨k,hk⟩:=he
  exact (mul_right_cancel₀ hk (h k))
#print axioms actualWindowGaugeFourierKernel
#print axioms actualWindowGaugeFourierKernel_unique
end
end XuGap
