import ChargeLimit.MixingGap
import ChargeLimit.MixingDichotomy

/-! A vanishing projective discrepancy transports each relative test and forces common finite limits wherever a responsive slot exists. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Mixing
variable {ι : Type*} {l : Filter ι} {r x y : ι → ℂ} {s t z : ℂ}

variable {p : ι → ℂ}

lemma gap_symm (p q : ℂ) : gap p q = gap q p := by
  rw [gap,norm_sub_rev,mul_comm,gap]

lemma switch_iff (hx : Tendsto x l (𝓝 s)) (hy : Tendsto y l (𝓝 t))
    (hg : Tendsto (fun i => gap (p i) (r i)) l (𝓝 0)) :
    Tendsto (fun i => relative (p i) (x i) (y i)) l (𝓝 0) ↔
      Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 0) := by
  have he : Tendsto (fun i => gap (r i) (p i)) l (𝓝 0) := by
    exact hg.congr' (Eventually.of_forall fun i => gap_symm (p i) (r i))
  exact ⟨switch hx hy he,switch hx hy hg⟩

lemma common (hg : Tendsto (fun i => gap (p i) (r i)) l (𝓝 0))
    (hr : Tendsto r l (𝓝 z)) : Tendsto p l (𝓝 z) := by
  have he := relative_limit hr (tendsto_const_nhds (x:=-z)) (tendsto_const_nhds (x:=(1:ℂ)))
  rw [show relative z (-z) 1 = 0 by simp [relative]] at he
  have ht := switch tendsto_const_nhds tendsto_const_nhds hg he
  simpa only [neg_neg,div_one] using
    determined tendsto_const_nhds tendsto_const_nhds one_ne_zero ht

lemma common_gap (hp : Tendsto p l (𝓝 z)) (hr : Tendsto r l (𝓝 z)) :
    Tendsto (fun i => gap (p i) (r i)) l (𝓝 0) := by
  have ht := (hp.sub hr).norm.div ((hp.norm.const_add 1).mul (hr.norm.const_add 1))
    (mul_ne_zero (positive z).ne' (positive z).ne')
  rw [sub_self,norm_zero,zero_div] at ht
  exact ht

end ChargeLimit.Mixing
