import CollisionJet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Translation and a smooth partition of unity in one coordinate

The translates of the smooth step difference telescope for compact
tests. In a fixed coordinate strip the Schwartz seminorms of translates
decay quadratically with the translation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper.Occupied
open Filter
open scoped Topology ContDiff SchwartzMap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orbitTranslate (v : E) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) :=
  SchwartzMap.compSubConstCLM ℂ (-v)

theorem orbitTranslate_apply (v : E) (f : 𝓢(E,ℂ)) (x : E) :
    orbitTranslate v f x = f (x+v) := by simp [orbitTranslate]

theorem orbitTranslate_comp (v w : E) (f : 𝓢(E,ℂ)) :
    orbitTranslate v (orbitTranslate w f) = orbitTranslate (v+w) f := by
  ext x
  simp only [orbitTranslate_apply,add_assoc]

private theorem translate_small (k j : ℕ) (f : 𝓢(E,ℂ)) {v : E} (hv : ‖v‖ ≤ 1) :
    SchwartzMap.seminorm ℂ k j (orbitTranslate v f - f) ≤
      (2^k * 2^k * jetSize k (j+1) f)*‖v‖ := by
  let C := 2^k * 2^k * jetSize k (j+1) f
  have hc : 0 ≤ jetSize k (j+1) f := apply_nonneg _ _
  have hC : 0 ≤ C := by unfold C; positivity
  refine SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity) (fun x => ?_)
  have hp : 0 < (1+‖x‖)^k := by positivity
  have H (z : E) (hz : z ∈ segment ℝ x (x+v)) :
      ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ C/(1+‖x‖)^k := by
    have h : ‖z-x‖ ≤ 1 :=
      (norm_sub_le_of_mem_segment hz).trans (by rwa [add_sub_cancel_left])
    have hx : 1+‖x‖ ≤ 2*(1+‖z‖) := by
      rw [norm_sub_rev] at h
      linarith [norm_le_norm_sub_add x z,norm_nonneg z]
    rw [norm_fderiv_iteratedFDeriv,le_div_iff₀ hp,mul_comm]
    calc
      _ ≤ (2*(1+‖z‖))^k * ‖iteratedFDeriv ℝ (j+1) f z‖ := by gcongr
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        unfold C
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(k,j+1)) le_rfl le_rfl f z)
          (by positivity)
  have h := (convex_segment x (x+v)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=iteratedFDeriv ℝ j f) (fun y _ =>
      ((f.smooth (j+1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)) y)
    H (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left] at h
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (⇑(orbitTranslate v f) - ⇑f) x‖ ≤ C*‖v‖
  rw [iteratedFDeriv_sub_apply ((orbitTranslate v f).smooth j).contDiffAt (f.smooth j).contDiffAt,
    show ⇑(orbitTranslate v f) = fun y => f (y+v) from funext (orbitTranslate_apply v f),
    iteratedFDeriv_comp_add_right]
  calc
    _ ≤ (1+‖x‖)^k * (C/(1+‖x‖)^k * ‖v‖) := by gcongr; exact le_add_of_nonneg_left zero_le_one
    _ = _ := by rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem orbitTranslate_continuous (f : 𝓢(E,ℂ)) :
    Continuous (fun v => orbitTranslate v f) := by
  have at_zero (g : 𝓢(E,ℂ)) : Tendsto (fun v => orbitTranslate v g) (𝓝 0) (𝓝 g) := by
    apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
    rintro ⟨k,j⟩ ε hε
    let C := 2^k * 2^k * jetSize k (j+1) g
    have hv : Tendsto (fun v : E => C*‖v‖) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_const (y:=C)).mul (continuous_norm (E:=E))).tendsto (0:E)
    filter_upwards [hv.eventually (gt_mem_nhds hε),
      Metric.ball_mem_nhds (0:E) zero_lt_one] with v hv' h
    rw [Metric.mem_ball,dist_zero_right] at h
    exact (translate_small k j g h.le).trans_lt hv'
  rw [continuous_iff_continuousAt]
  intro v
  have hs : Tendsto (fun w : E => w-v) (𝓝 v) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto v (f:=fun w : E => w-v)
  refine ((at_zero (orbitTranslate v f)).comp hs).congr ?_
  intro w
  simp only [Function.comp_apply,orbitTranslate_comp,sub_add_cancel]

namespace Axis

def tile (t : ℝ) : ℂ := (Real.smoothTransition (t+1) : ℂ) - Real.smoothTransition t

theorem tile_smooth : ContDiff ℝ ∞ tile := by
  have ha : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (x+1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact (Complex.ofRealCLM.contDiff.comp ha).sub
    (Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff)

theorem tile_strip {x : ℝ} (h : tile x ≠ 0) : |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra! hx
    exact h (by unfold tile; rw [Real.smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),sub_self])
  · by_contra! hx
    exact h (by unfold tile; rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1),
      Real.smoothTransition.one_of_one_le hx.le,sub_self])

theorem tile_compact : HasCompactSupport tile := by
  exact (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ h => abs_le.mp (tile_strip h)) isClosed_Icc)

variable (φ : E →L[ℝ] ℝ) (v : E)

def localize (t : ℝ) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (tile ∘ φ)).comp (orbitTranslate (t • v))

theorem localize_apply (t : ℝ) (f : 𝓢(E,ℂ)) (x : E) :
    localize φ v t f x = tile (φ x) * f (x+t • v) := by
  have he := (tile_compact.hasTemperateGrowth tile_smooth).comp φ.hasTemperateGrowth
  rw [localize,ContinuousLinearMap.comp_apply,SchwartzMap.smulLeftCLM_apply_apply he,
    orbitTranslate_apply]
  rfl

theorem localize_continuous (f : 𝓢(E,ℂ)) : Continuous (fun t => localize φ v t f) :=
  (SchwartzMap.smulLeftCLM ℂ (tile ∘ φ)).continuous.comp
    ((orbitTranslate_continuous f).comp (continuous_id.smul continuous_const))

private theorem tile_deriv (i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖iteratedFDeriv ℝ i (tile ∘ φ) x‖ ≤ A := by
  let f := tile_compact.toSchwartzMap tile_smooth
  obtain ⟨C,hC,h⟩ := f.decay 0 i
  refine ⟨C*‖φ‖^i,by positivity,fun x => ?_⟩
  rw [φ.iteratedFDeriv_comp_right tile_smooth _ (i:=i) (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_zero,one_mul] using! h (φ x))
    (by positivity)

variable (hφ : ∀ x, |φ x| ≤ ‖x‖) (hv : ‖v‖ ≤ 1) (he : φ v = 1)
include hφ hv he

private theorem distance_gain (t : ℝ) {x : E} (hx : |φ x| ≤ 1) {k w : ℕ} (hk : k ≤ w) :
    (1+t^2)*‖x‖^k ≤ (2*2^w) * (1+‖x+t • v‖)^(w+2) := by
  let y := x+t • v
  have ht : |t| ≤ 1+‖y‖ := by
    have eq : t = φ y - φ x := by simp [y,map_add,he]
    calc
      |t| = |φ y - φ x| := congrArg abs eq
      _ ≤ |φ y| + |φ x| := abs_sub _ _
      _ ≤ 1+‖y‖ := by linarith [hφ y]
  have hxy : ‖x‖ ≤ 2*(1+‖y‖) := by
    have hs : ‖x-y‖ ≤ |t| := by
      rw [show x-y = -(t • v) from by simp [y],norm_neg,norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
    linarith [norm_le_norm_sub_add x y]
  have hsq : 1+t^2 ≤ 2*(1+‖y‖)^2 := by
    have hsq1 : t^2 ≤ (1+‖y‖)^2 := by rw [← sq_abs]; gcongr
    have hsq2 : (1:ℝ) ≤ (1+‖y‖)^2 := one_le_pow₀ (by simp)
    linarith
  have hx' : ‖x‖^k ≤ (2*(1+‖y‖))^w :=
    (pow_le_pow_left₀ (norm_nonneg x) hxy k).trans (pow_le_pow_right₀ (by
      linarith [norm_nonneg y]) hk)
  refine (mul_le_mul hsq hx' (by positivity) (by positivity)).trans_eq ?_
  unfold y
  rw [mul_pow,pow_add]
  ring

theorem localize_bound (w m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (f : 𝓢(E,ℂ)),
      jetSize w m (localize φ v t f) ≤ A * jetSize (w+2) m f * (1+t^2)⁻¹ := by
  choose C hC hc using tile_deriv φ
  let D (j i : ℕ) := (j.choose i:ℝ) * C i * (2*2^w) * 2^(w+2)
  have hD (j i : ℕ) : 0 ≤ D j i := by unfold D; have := hC i; positivity
  let B (j : ℕ) := ∑ i ∈ Finset.range (j+1), D j i
  have hB (j : ℕ) : 0 ≤ B j := Finset.sum_nonneg fun i _ => hD j i
  let A := ∑ j ∈ Finset.range (m+1), B j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => hB j
  refine ⟨A,hA,fun t f => ?_⟩
  let T := jetSize (w+2) m f
  have hT : 0 ≤ T := apply_nonneg _ _
  have hpos : 0 ≤ A * T * (1+t^2)⁻¹ := by positivity
  refine Seminorm.finset_sup_apply_le hpos ?_
  rintro ⟨k,j⟩ hkj
  obtain ⟨hk,hj⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkj)
  refine SchwartzMap.seminorm_le_bound ℂ k j _ hpos (fun x => ?_)
  rw [show ⇑(localize φ v t f) = fun z => tile (φ z) * f (z+t • v) from
    funext (localize_apply _ _ _ _),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he' := norm_iteratedFDeriv_mul_le (tile_smooth.comp φ.contDiff)
    (f.smooth'.comp (contDiff_id.add (contDiff_const (c:=t • v)))) x (n:=j) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ ‖x‖^k)) (by positivity : 0 ≤ 1+t^2)).trans ?_
  refine le_trans (b:=B j * T) ?_
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=B) (fun i _ => hB i)
      (Finset.mem_range_succ_iff.mpr hj)) hT)
  unfold B
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hz : iteratedFDeriv ℝ i (tile ∘ φ) x = 0
  · rw [hz,norm_zero,mul_zero,zero_mul,mul_zero,zero_mul]
    exact mul_nonneg (hD j i) hT
  have hx : |φ x| ≤ 1 :=
    closure_minimal (fun _ h => tile_strip h)
      (isClosed_le φ.continuous.abs continuous_const) (support_iteratedFDeriv_subset i hz)
  have hb : (1+‖x+t • v‖)^(w+2) * ‖iteratedFDeriv ℝ (j-i) f (x+t • v)‖ ≤ 2^(w+2) * T :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(w+2,m))
      le_rfl ((Nat.sub_le _ _).trans hj) f _
  have hu := distance_gain φ v hφ hv he t hx hk
  change ‖x‖^k * ((j.choose i:ℝ) * ‖iteratedFDeriv ℝ i (tile ∘ φ) x‖ *
    ‖iteratedFDeriv ℝ (j-i) (fun z => f (z+t • v)) x‖) * (1+t^2) ≤ D j i * T
  rw [iteratedFDeriv_comp_add_right]
  calc
    _ = (j.choose i:ℝ) * ‖iteratedFDeriv ℝ i (tile ∘ φ) x‖ *
        ((1+t^2)*‖x‖^k*‖iteratedFDeriv ℝ (j-i) f (x+t • v)‖) := by ring
    _ ≤ (j.choose i:ℝ) * C i *
        (2*2^w*((1+‖x+t • v‖)^(w+2)*‖iteratedFDeriv ℝ (j-i) f (x+t • v)‖)) := by
      rw [← mul_assoc (2*2^w)]
      have := hC i
      gcongr
      exact hc i x
    _ ≤ (j.choose i:ℝ) * C i * (2*2^w*(2^(w+2)*T)) := by have := hC i; gcongr
    _ = _ := by unfold D; ring

end Axis
end
end Paper.Occupied
