import ChargeLimit.FullRead

/-! A common analytic line through complex configurations. In
Euclidean coordinates it interpolates the imaginary parts. In the
Minkowski tube the spatial imaginary components shrink, while the
imaginary time is unchanged. -/
noncomputable section
open Paper Complex Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered
variable {k : ℕ} {z : ComplexPoints k}

def interpolate (z : ComplexPoints k) (s : ℂ) : ComplexPoints k :=
  fun i μ => if μ = 3 then (z i μ).im * I - s*I*(z i μ).re
    else (z i μ).re + s*(z i μ).im

lemma interpolate_diff (z : ComplexPoints k) : Differentiable ℂ (interpolate z) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro μ
  unfold interpolate
  split <;> fun_prop

@[simp] lemma interpolate_end (z : ComplexPoints k) : interpolate z I = z := by
  funext i μ
  apply Complex.ext <;> by_cases h : μ = 3 <;> simp [interpolate,h]

lemma interpolate_real (z : ComplexPoints k) (t : ℝ) :
    ∃ x : Points k, interpolate z t = euclidean x := by
  refine ⟨fun i => WithLp.toLp 2 fun μ => if μ = 3 then t*(z i μ).re - (z i μ).im
    else (z i μ).re + t*(z i μ).im,?_⟩
  funext i μ
  by_cases h : μ = 3 <;> simp [interpolate,euclidean,h]
  ring

lemma interpolate_tube (hz : z ∈ tube k) :
    Set.MapsTo (interpolate z) (segment ℝ 0 I) (tube k) := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩ i j hij
  have he (μ : Fin 4) :
      (interpolate z (a • 0 + b • I) i μ - interpolate z (a • 0 + b • I) j μ).im =
      (if μ = 3 then 1 else b) * (z i μ - z j μ).im := by
    by_cases h : μ = 3 <;> simp [interpolate,h,Complex.real_smul,mul_sub]
  obtain ⟨ht,hq⟩ := hz i j hij
  refine ⟨by simpa only [he,if_true,one_mul] using ht,?_⟩
  have hd (x : ℝ) : (b*x)^2 ≤ x^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  simp only [lorentzForm,he,Fin.sum_univ_four,metric,show (0:Fin 4) ≠ 3 by decide,
    show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide,if_true,if_false,one_mul] at hq ⊢
  nlinarith [hd (z i 0 - z j 0).im,hd (z i 1 - z j 1).im,hd (z i 2 - z j 2).im]

lemma nodal : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
  exact ofReal_ne_zero.mpr (node_pos n).ne'

theorem line_identity {U : Set (ComplexPoints k)} (ho : IsOpen U)
    (hs : Set.MapsTo (interpolate z) (segment ℝ 0 I) U)
    {A B : ComplexPoints k → ℂ} (ha : DifferentiableOn ℂ A U)
    (hb : DifferentiableOn ℂ B U)
    (he : ∀ x : Points k, euclidean x ∈ U → A (euclidean x) = B (euclidean x)) :
    A z = B z := by
  have hd {F : ComplexPoints k → ℂ} (hf : DifferentiableOn ℂ F U) :
      AnalyticOnNhd ℂ (F ∘ interpolate z) (segment ℝ 0 I) := by
    have h := hf.comp (s:=interpolate z ⁻¹' U) (interpolate_diff z).differentiableOn
      (fun _ hx => hx)
    exact fun _ hx => h.analyticOnNhd (ho.preimage (interpolate_diff z).continuous) _ (hs hx)
  have h0 := hs (left_mem_segment ℝ (0:ℂ) I)
  have ht := (interpolate_diff z).continuous.continuousAt.tendsto.comp nodes_tend
  have hh : ∃ᶠ t in 𝓝[≠] (0:ℂ), (A ∘ interpolate z) t = (B ∘ interpolate z) t := by
    apply nodal.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually (ho.mem_nhds h0)] with n hn
    obtain ⟨x,hx⟩ := interpolate_real z (node n)
    simp only [Function.comp_apply,hx] at hn ⊢
    exact he x hn
  have hu := (hd ha).eqOn_of_preconnected_of_frequently_eq (hd hb)
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ 0 I) hh (right_mem_segment ℝ 0 I)
  simpa using hu

end ChargeLimit.Rotation
