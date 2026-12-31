import ChargeLimit.FlowVertical

/-! Strong boundary data determine the entire tube action.
Continuation along one complex line suffices after the time axis. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

variable {K L : Flow E} {t : ℝ}

def straight (z : Four) (y : X) (s : ℂ) := z + s • coord y

lemma coord_scale (r : ℝ) (x : X) : coord (r • x) = (r:ℂ) • coord x := by
  ext i
  simp [coord]

lemma straight_real (t : ℝ) (x y : X) (r : ℝ) :
    straight (front t x) y r = front t (x+r • y) := by
  rw [straight,front,front,coord_add,coord_scale,add_assoc]

lemma straight_mem {y : X} {w : ℂ} (hz : z ∈ future) (hw : straight z y w ∈ future) :
    MapsTo (straight z y) (segment ℝ 0 w) future := by
  rintro _ ⟨a,b,ha,hb,he,rfl⟩
  have hh := convex_future hz hw ha hb he
  rw [straight,smul_add,← add_assoc,← add_smul,he,one_smul] at hh
  rw [straight,smul_zero,zero_add,smul_assoc]
  exact hh

omit [CompleteSpace E] in
theorem along_line (K : Flow E) (P : EndOp E →L[ℂ] ℂ)
    {y : X} {w : ℂ} (hz : z ∈ future) (hw : straight z y w ∈ future) :
    AnalyticOnNhd ℂ (fun s => P (K.act (straight z y s))) (segment ℝ 0 w) := by
  have hd : Differentiable ℂ (straight z y) := by unfold straight; fun_prop
  have ho := future_open.preimage hd.continuous
  exact ((P.differentiable.comp_differentiableOn (K.holomorphic.comp hd.differentiableOn
    (mapsTo_preimage _ _))).analyticOnNhd ho).mono (straight_mem hz hw)

lemma decomposition (z : Four) : ∃ x y : X, straight (front 1 x) y I = z := by
  let v := z - tick 1
  let x : X := WithLp.toLp 2 fun μ => (v μ).re
  have he : coord x + I • coord (vectorIm v) = v := by
    funext μ
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm I]
    exact re_add_im (v μ)
  exact ⟨x,vectorIm v,by rw [straight,front,add_assoc,he]; exact add_sub_cancel _ _⟩

theorem Realizes.unique (h : Realizes R K) (h' : Realizes R L) (hz : z ∈ future) :
    K.act z = L.act z := by
  obtain ⟨x,y,he⟩ := decomposition z
  rw [← he] at hz ⊢
  ext u
  apply ext_inner_left ℂ
  intro v
  let P := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ E u)
  refine identify (along_line K P (front_mem one_pos x) hz)
    (along_line L P (front_mem one_pos x) hz) ?_
  intro r
  simp only [straight_real]
  exact congrArg P (h.front_eq h' one_pos _)

end ChargeLimit.Heat
