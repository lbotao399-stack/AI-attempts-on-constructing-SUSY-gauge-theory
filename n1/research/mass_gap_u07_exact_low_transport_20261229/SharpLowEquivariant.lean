import XuGap.SharpLowFrames
import XuGap.SharpLowTransfer

/-!
# The clamped correction respects linear and antilinear changes of frame
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ E']
    (S : E ≃+ E') (hn : ∀ x, ‖S x‖ = ‖x‖)
    {W : E →ₗ[ℂ] E} {W' : E' →ₗ[ℂ] E'}
    (hw : ∀ x, S (W x) = W' (S x))

include hn hw in
theorem norm_transport :
    ‖W.toContinuousLinearMap‖ = ‖W'.toContinuousLinearMap‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖W x‖ ≤ _
    rw [← hn (W x),hw,← hn x]
    exact W'.toContinuousLinearMap.le_opNorm (S x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    obtain ⟨x,rfl⟩ := S.surjective y
    change ‖W' (S x)‖ ≤ _
    rw [← hw,hn,hn]
    exact W.toContinuousLinearMap.le_opNorm x

variable (hr : ∀ (t : ℝ) x, S ((t:ℂ) • x) = (t:ℂ) • S x)

include hn hw hr in
theorem clamp_transport (c : ℝ) (x : E) :
    S (clamp c W x) = clamp c W' (S x) := by
  rw [clamp,clamp,LinearMap.smul_apply,LinearMap.smul_apply,hr,hw,
    radius,radius,norm_transport S hn hw]

variable {P F : E →ₗ[ℂ] E} {P' F' : E' →ₗ[ℂ] E'}
    (hp : ∀ x, S (P x) = P' (S x)) (hf : ∀ x, S (F x) = F' (S x))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)

include hn hr hp hf in
theorem solve_transport (x : E) :
    S (recover hc hc' P F x) = recover hc hc' P' F' (S x) := by
  have h : ∀ v, S (correction P F v) = correction P' F' (S v) := by
    intro v
    rw [correction_apply,frame_hidden S hp,hf,correction_apply]
  symm
  rw [recover_iff,← clamp_transport S hn h hr,← map_sub,recover_equation,hp]

#print axioms XuGap.SharpLow.norm_transport
#print axioms XuGap.SharpLow.clamp_transport
#print axioms XuGap.SharpLow.solve_transport

end XuGap.SharpLow
