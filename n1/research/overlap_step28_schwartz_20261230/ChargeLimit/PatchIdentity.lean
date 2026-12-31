import ChargeLimit.EnvelopeBoundary

/-! An arbitrary nonempty open piece of the ordered chamber
determines the continued function and its frequency distribution. -/
noncomputable section
open Paper Complex Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Reconstruction
open Ordered Tubes
variable {k : ℕ} {U : Set (Points k)} {x y : Points k}

def chord (x y : Points k) (t : ℂ) : ComplexPoints k :=
  euclidean x + t • (euclidean y - euclidean x)

lemma chord_real (x y : Points k) (t : ℝ) :
    chord x y t = euclidean (x + t • (y-x)) := by
  funext i μ
  by_cases hm : μ = 3 <;>
    simp [chord,Paper.euclidean,hm]
  ring

lemma chord_inside (hx : x ∈ chamber k) (hy : y ∈ chamber k) :
    Set.MapsTo (chord x y) (segment ℝ 0 1) (tube k) := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  rw [smul_zero,zero_add,Complex.real_smul,mul_one,chord_real,← chamber_iff]
  intro i j hij
  have he : 0 < a * (x i 3 - x j 3) + b * (y i 3 - y j 3) := by
    rcases ha.eq_or_lt with e|e
    · have h : b = 1 := by linarith
      simpa [← e,h] using sub_pos.mpr (hy i j hij)
    exact add_pos_of_pos_of_nonneg (mul_pos e (sub_pos.mpr (hx i j hij)))
      (mul_nonneg hb (sub_nonneg.mpr (hy i j hij).le))
  rw [show a = 1-b by linarith] at he
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]
  linarith

lemma chamber_zero {A : ComplexPoints k → ℂ} (h : DifferentiableOn ℂ A (tube k))
    (hx : x ∈ chamber k) (he : ∀ᶠ v in 𝓝 x, A (euclidean v) = 0) (hy : y ∈ chamber k) :
    A (euclidean y) = 0 := by
  have hd : Differentiable ℂ (chord x y) := by unfold chord; fun_prop
  have ho := (tube_open k).preimage hd.continuous
  have hg : DifferentiableOn ℂ (A ∘ chord x y) (chord x y ⁻¹' tube k) :=
    h.comp hd.differentiableOn (fun _ g => g)
  have hs : AnalyticOnNhd ℂ (A ∘ chord x y) (segment ℝ 0 1) :=
    fun _ hz => hg.analyticOnNhd ho _ (chord_inside hx hy hz)
  have ht : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
    exact ofReal_ne_zero.mpr (node_pos n).ne'
  have hv : Tendsto (fun n => x + node n • (y-x)) atTop (𝓝 x) := by
    simpa using (node_tendsto.mono_right nhdsWithin_le_nhds).smul_const (y-x) |>.const_add x
  have hh : ∃ᶠ z in 𝓝[≠] (0:ℂ), (A ∘ chord x y) z = (fun _ => (0:ℂ)) z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hv.eventually he] with n hn
    simp only [Function.comp_apply,chord_real,hn]
  have hu := hs.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ 0 1) hh (right_mem_segment ℝ 0 1)
  simpa [chord] using hu

def InPatch (U : Set (Points k)) (f : 𝓢(Points k,ℂ)) : Prop :=
  TimeOrdered f ∧ tsupport f ⊆ U

lemma patch_probes (hx : x ∈ chamber k) (hu : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, InPatch U (pointTest x n) := by
  filter_upwards [pointTest_ordered hx,window_tendsto x hu] with n hn hw
  refine ⟨hn,?_⟩
  exact (closure_mono fun y h => by
    change (kernel x n y : ℂ) ≠ 0 at h
    exact show kernel x n y ≠ 0 by exact_mod_cast h).trans hw

lemma sample_zero (l : Fin k → Paper.Field) {F : Functional k} (h : Restricted F)
    (hx : x ∈ chamber k) (hz : ∃ᶠ n in atTop, project l (continuation F) (pointTest x n) = 0) :
    continuation F (euclidean x) = 0 := by
  have hp := point_limit hx (h.holomorphic.continuousOn.comp euclidean_cont.continuousOn
    (fun y hy => (chamber_iff y).mp hy))
  refine tendsto_nhds_unique_of_frequently_eq hp tendsto_const_nhds (hz.mono fun n hn => ?_)
  apply (mul_eq_zero_iff_right (factor_ne l)).mp
  rw [← MeasureTheory.integral_mul_const]
  refine Eq.trans ?_ hn
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)

lemma open_zero (l : Fin k → Paper.Field) (hU : IsOpen U) (hne : (U ∩ chamber k).Nonempty)
    {F : Functional k} (h : Restricted F)
    (hz : ∀ x ∈ U ∩ chamber k, continuation F (euclidean x) = 0) : F = 0 := by
  let D : Data := ⟨fun _ _ => 0⟩
  obtain ⟨x,hx⟩ := hne
  have he : ∀ᶠ v in 𝓝 x, continuation F (euclidean v) = 0 :=
    ((hU.inter (chamber_open k)).eventually_mem hx).mono hz
  have hr : Realizes D l F := by
    refine ⟨h,fun f hf => ?_⟩
    change 0 = _
    symm
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards with v
    by_cases hv : v ∈ tsupport f
    · rw [chamber_zero h.holomorphic hx.2 he (hf.2 hv),mul_zero]
      rfl
    simp [image_eq_zero_of_notMem_tsupport hv]
  refine hr.unique ⟨fun _ _ _ _ => rfl,?_⟩
  intro f _
  simp [D,project,continuation]

theorem patch_zero (l : Fin k → Paper.Field) (hU : IsOpen U) (hne : (U ∩ chamber k).Nonempty)
    {F : Functional k} (h : Restricted F)
    (hz : ∀ f : 𝓢(Points k,ℂ), InPatch U f → project l (continuation F) f = 0) :
    F = 0 := by
  apply open_zero l hU hne h
  intro x hx
  exact sample_zero l h hx.2 ((patch_probes hx.2 (hU.mem_nhds hx.1)).frequently.mono
    fun _ hn => hz _ hn)

end ChargeLimit.Reconstruction
