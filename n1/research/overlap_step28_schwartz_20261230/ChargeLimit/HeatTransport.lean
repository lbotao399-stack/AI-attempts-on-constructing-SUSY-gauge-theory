import ChargeLimit.CompactPhase
import ChargeLimit.HeatSlice

/-! Translate a slice in a complex direction by analytic continuation
of the real change of variables. The frequency test must be compact.
This proof makes no assertion of positivity or spectral support. -/
noncomputable section
open Paper Complex Set Filter MeasureTheory FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {z v : ComplexPoints k} {t : ℂ}
  {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ}

def track (z v : ComplexPoints k) (a : ℂ) := z + a • v

lemma track_diff (z v : ComplexPoints k) : Differentiable ℂ (track z v) := by
  unfold track
  fun_prop

lemma track_inside (hz : z ∈ tube k) (ht : track z v t ∈ tube k) :
    MapsTo (track z v) (segment ℝ 0 t) (tube k) := by
  rintro _ ⟨a,b,ha,hb,he,rfl⟩
  have hh := convex_tube k hz ht ha hb he
  rw [track,smul_add,← add_assoc,← add_smul,he,one_smul] at hh
  rw [track,smul_zero,zero_add,smul_assoc]
  exact hh

lemma identify {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (segment ℝ 0 t))
    (hG : AnalyticOnNhd ℂ G (segment ℝ 0 t)) (hn : ∀ r : ℝ, F r = G r) : F t = G t := by
  have ht : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
    exact ofReal_ne_zero.mpr (node_pos n).ne'
  have he : ∃ᶠ a in 𝓝[≠] (0:ℂ), F a = G a :=
    ht.frequently (Eventually.of_forall fun n => hn (node n)).frequently
  exact hF.eqOn_of_preconnected_of_frequently_eq hG (convex_segment _ _).isPreconnected
    (left_mem_segment _ _ _) he (right_mem_segment _ _ _)

lemma slice_real (H : ComplexPoints k → ℂ) (z : ComplexPoints k) (x : Bundle k)
    (φ : 𝓢(Bundle k,ℂ)) :
    slice H (z + realAxis x) φ = slice H z (modulate φ x) := by
  unfold slice smear
  rw [← integral_add_left_eq_self (fun a => 𝓕 (modulate φ x) a * H (z + realAxis a)) x]
  simp only [transform_modulate,add_sub_cancel_left,real_add,add_assoc]

theorem Bound.transport (h : Bound H N C) (hz : z ∈ tube k) (x : Bundle k)
    (ht : z + t • realAxis x ∈ tube k) {φ : 𝓢(Bundle k,ℂ)} (hφ : HasCompactSupport (⇑φ)) :
    slice H (z + t • realAxis x) φ = slice H z (phase hφ (t • realAxis x)) := by
  let Z := track z (realAxis x)
  let U := Z ⁻¹' tube k
  have hd := track_diff z (realAxis x)
  have ho : IsOpen U := (tube_open k).preimage hd.continuous
  have hF := h.holomorphic ho hd (mapsTo_preimage Z (tube k)) φ
  have hG : Differentiable ℂ (fun a : ℂ => h.frequency hz (phase hφ (a • realAxis x))) :=
    (analytic_phase hφ (h.frequency hz)).comp (differentiable_id.smul_const _)
  refine identify (t:=t) ((hF.analyticOnNhd ho).mono (track_inside hz ht))
    (G:=fun a => h.frequency hz (phase hφ (a • realAxis x)))
    (fun a _ => (hG.differentiableOn.analyticOnNhd isOpen_univ) a (mem_univ a)) ?_
  intro r
  dsimp only [track,Bound.frequency_apply]
  rw [← real_scale,slice_real]
  congr 1
  ext ξ
  rw [modulate_apply,phase_apply,real_exponent]
  rfl

end ChargeLimit.Heat
