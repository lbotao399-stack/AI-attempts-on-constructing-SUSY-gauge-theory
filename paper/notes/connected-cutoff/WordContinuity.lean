import CompactMotion
import SchwartzComplete

/-! Matrix element continuity for domain vectors implies Hilbert norm
continuity in each Schwartz argument of a word. There is no assumed
continuity of the individual field operators in the Hilbert norm. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

namespace QuantumTheory

theorem word_linear (w : List (Field × 𝓢(Space,ℂ))) (z : ℂ) (x y : T.domain) :
    T.word w (z • x + y) = z • T.word w x + T.word w y := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change T.field _ _ (T.word w (z • x + y)) =
      z • T.field _ _ (T.word w x) + T.field _ _ (T.word w y)
    rw [ih,map_add,map_smul]

end QuantumTheory

namespace IsWightman
variable (hw : IsWightman T)
include hw

/-- Dense test vectors detect lower semicontinuity of the Hilbert norm.
On Schwartz space this seminorm is then continuous by Baire. -/
theorem strong_schwartz (L : 𝓢(Space,ℂ) →ₗ[ℂ] T.H)
    (hL : ∀ ψ : T.domain, Continuous fun f => ⟪L f,(ψ:T.H)⟫_ℂ) :
    Continuous L := by
  letI := schwartz_barrelled Space
  have hnorm : Continuous (fun f => ‖L f‖) := by
    apply ((normSeminorm ℂ T.H).comp L).continuous_of_lowerSemicontinuous
    intro f b hb
    change b < ‖L f‖ at hb
    change ∀ᶠ g in 𝓝 f, b < ‖L g‖
    by_cases hb' : b < 0
    · exact Eventually.of_forall fun _ => hb'.trans_le (norm_nonneg _)
    have hpos := lt_of_le_of_lt (le_of_not_gt hb') hb
    have hopen : IsOpen {v : T.H | b * ‖v‖ < ‖⟪L f,v⟫_ℂ‖} :=
      isOpen_lt (continuous_const.mul continuous_id.norm)
        (continuous_const.inner (𝕜:=ℂ) continuous_id).norm
    have hmem : L f ∈ {v : T.H | b * ‖v‖ < ‖⟪L f,v⟫_ℂ‖} := by
      change b * ‖L f‖ < ‖⟪L f,L f⟫_ℂ‖
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_norm,sq]
      exact mul_lt_mul_of_pos_right hb hpos
    obtain ⟨v,hv,hv'⟩ := (mem_closure_iff.mp (hw.dense_domain (L f))) _ hopen hmem
    let ψ : T.domain := ⟨v,hv'⟩
    filter_upwards [((hL ψ).norm.tendsto f).eventually (lt_mem_nhds hv)] with g hg
    exact lt_of_mul_lt_mul_right (hg.trans_le (norm_inner_le_norm _ _)) (norm_nonneg v)
  rw [continuous_iff_continuousAt]
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (hnorm.tendsto (f-f)).comp
    ((tendsto_id : Tendsto id (𝓝 f) (𝓝 f)).sub (tendsto_const_nhds (x:=f)))
  simp only [Function.comp_def,sub_self,map_zero,norm_zero,map_sub,id_eq] at h
  exact h

theorem word_slot_continuous (w : List (Field × 𝓢(Space,ℂ))) (l : Field) (x : T.domain) :
    Continuous fun f => (T.word w (T.field l f x) : T.H) := by
  let F (f : 𝓢(Space,ℂ)) : T.H := T.word w (T.field l f x)
  have hl (z : ℂ) (f g : 𝓢(Space,ℂ)) : F (z • f + g) = z • F f + F g := by
    simp only [F,hw.linear,QuantumTheory.word_linear,Submodule.coe_add,Submodule.coe_smul_of_tower]
  have hzero : F 0 = 0 := by
    have h := hl 1 0 0
    simp only [one_smul,add_zero] at h
    exact add_left_cancel (show F 0 + F 0 = F 0 + 0 by rw [← h,add_zero])
  let L : 𝓢(Space,ℂ) →ₗ[ℂ] T.H := {
    toFun := F
    map_add' := fun f g => by simpa only [one_smul] using hl 1 f g
    map_smul' := fun z f => by simpa only [add_zero,hzero,RingHom.id_apply] using hl z f 0 }
  apply hw.strong_schwartz L
  change ∀ ψ : T.domain, Continuous fun f => ⟪(T.word w (T.field l f x):T.H),(ψ:T.H)⟫_ℂ
  clear L hzero hl F
  induction w with
  | nil =>
    intro ψ
    have h := (hw.tempered l ψ x).star
    simp only [← starRingEnd_apply,inner_conj_symm] at h
    exact h
  | cons p w ih =>
    obtain ⟨m,g⟩ := p
    intro ψ
    let h : 𝓢(Space,ℂ) := g.postcompCLM Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
    have hh : ∀ z, h z = star (g z) := fun _ => rfl
    change Continuous fun f => ⟪(T.field m g (T.word w (T.field l f x)):T.H),(ψ:T.H)⟫_ℂ
    simp_rw [hw.adjoint m g h _ ψ hh]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ih (T.field i h ψ))

end IsWightman
end
end Paper
