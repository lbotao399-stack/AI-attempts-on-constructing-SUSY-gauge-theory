import ChargeLimit.ChannelFive

/-! At the linearized level every Bianchi test occurs as the derivative of an exact curvature. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def Hessian (H : Tensor ℂ) := ∀ μ r s, H μ r s = H r μ s
def curl (H : Tensor ℂ) : Tensor ℂ := fun μ r s => H μ r s - H μ s r
def primitive (x : Tensor ℂ) : Tensor ℂ := fun μ r s => (x μ r s + x r μ s) / 3

lemma skew_curl (H : Tensor ℂ) : Skew (curl H) :=
  fun _ _ _ => (neg_sub _ _).symm

lemma Hessian.closed {H : Tensor ℂ} (h : Hessian H) : Closed (curl H) := by
  intro μ r s
  unfold curl
  rw [h μ s r,h s r μ,h r μ s]
  abel

lemma hessian_primitive (x : Tensor ℂ) : Hessian (primitive x) := by
  intro μ r s
  rw [primitive,primitive,add_comm]

theorem curl_primitive {x : Tensor ℂ} (hs : Skew x) (hc : Closed x) :
    curl (primitive x) = x := by
  funext μ r s
  simp only [curl,primitive,hs μ r s,hs r s μ]
  linear_combination (-1/3:ℂ) * hc μ r s

theorem hessian_iff : Equivalent A B ↔
    ∀ H : Tensor ℂ, Hessian H → applyTo A (curl H) = applyTo B (curl H) := by
  constructor
  · exact fun he H hH => he _ (skew_curl H) hH.closed
  intro he x hs hc
  simpa only [curl_primitive hs hc] using he _ (hessian_primitive x)

end ChargeLimit.Channel
