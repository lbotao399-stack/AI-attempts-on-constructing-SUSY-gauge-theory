import ChargeLimit.PositiveKernel

/-! Closure rules for the disk kernels used in reflection. A common
compact support in the real integration variables suffices for all
three regularity requirements. -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology
namespace ChargeLimit.Reflection
open Ordered
variable {K : ℂ → ℂ → ℂ}

lemma AnalyticKernel.const_mul (h : AnalyticKernel K) (u : ℂ) :
    AnalyticKernel (fun v w => u * K v w) :=
  ⟨continuousOn_const.mul h.continuous,fun w hw => (h.left w hw).const_mul u,
    fun v hv => (h.right v hv).const_mul u⟩

lemma analytic_sum {ι : Type*} (s : Finset ι) {A : ι → ℂ → ℂ → ℂ}
    (h : ∀ i ∈ s, AnalyticKernel (A i)) : AnalyticKernel (fun v w => ∑ i ∈ s, A i v w) :=
  ⟨continuousOn_finsetSum _ fun i hi => (h i hi).continuous,
    fun w hw => DifferentiableOn.fun_sum fun i hi => (h i hi).left w hw,
    fun v hv => DifferentiableOn.fun_sum fun i hi => (h i hi).right v hv⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] {S : Set X}

omit [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma supported_product {Y : Type*} [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    {U : Set Y} {S : Set Z} {f : X → ℂ} {A : Z → ℂ} {z : Y × X → Z}
    (hf : Continuous f) (ha : ContinuousOn A S) (hs : IsOpen S)
    (hz : ContinuousOn z (U ×ˢ univ)) (h : ∀ y ∈ U, ∀ x ∈ tsupport f, z (y,x) ∈ S) :
    ContinuousOn (fun a : Y × X => f a.2 * A (z a)) (U ×ˢ univ) := by
  rintro ⟨y,x⟩ hy
  by_cases hx : x ∈ tsupport f
  · have hc : ContinuousAt A (z (y,x)) := ha.continuousAt (hs.mem_nhds (h y hy.1 x hx))
    exact (hf.comp continuous_snd).continuousWithinAt.mul
      (hc.comp_continuousWithinAt (hz (y,x) hy))
  apply (continuousWithinAt_const (b:=(0:ℂ))).congr_of_eventuallyEq
  · have hh := continuous_snd.continuousWithinAt (x:=(y,x)) (s:=(U ×ˢ univ))
    filter_upwards [hh.preimage_mem_nhdsWithin ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)]
      with a ha
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport ha) _
  exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _

theorem analytic_integral (hs : IsCompact S) {G : (ℂ × ℂ) → X → ℂ}
    (hc : ContinuousOn G.uncurry ((disk ×ˢ disk) ×ˢ univ))
    (hz : ∀ b x, x ∉ S → G b x = 0)
    (hd : ∀ x ∈ S, DifferentiableOn ℂ (fun b => G b x) (disk ×ˢ disk)) :
    AnalyticKernel (fun v w => ∫ x, G (v,w) x ∂μ) := by
  have he (v w : ℂ) : (∫ x, G (v,w) x ∂μ) = ∫ x in S, G (v,w) x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hz (v,w))).symm
  constructor
  · exact continuousOn_integral_of_compact_support hs hc fun b x _ => hz b x
  · intro w hw
    simp_rw [he]
    apply compact_disk hs
    · exact hc.comp (f:=fun a : ℂ × X => ((a.1,w),a.2)) (by fun_prop)
        (fun a ha => ⟨⟨ha.1,hw⟩,mem_univ _⟩)
    intro x hx
    exact (hd x hx).comp (f:=fun v => (v,w)) (by fun_prop) fun _ hv => ⟨hv,hw⟩
  intro v hv
  simp_rw [he]
  apply compact_disk hs
  · exact hc.comp (f:=fun a : ℂ × X => ((v,a.1),a.2)) (by fun_prop)
      (fun a ha => ⟨⟨hv,ha.1⟩,mem_univ _⟩)
  intro x hx
  exact (hd x hx).comp (f:=fun w => (v,w)) (by fun_prop) fun _ hw => ⟨hv,hw⟩

end ChargeLimit.Reflection
