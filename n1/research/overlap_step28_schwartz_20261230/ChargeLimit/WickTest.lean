import ChargeLimit.MomentKernelChoice
import ChargeLimit.ParameterIntegral
import Mathlib.Analysis.Convex.PartitionOfUnity

/-! An ordered Euclidean observable is the evaluation of a *single*
Schwartz test, independent of the law and of the sector. Glue the
local Fourier-Laplace cutoffs by convexity in Schwartz space. Their
pairings, not the cutoffs themselves, agree on overlaps. -/
noncomputable section
open Paper MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Tubes
open Ordered Physical GNS
variable {k : ℕ} (l : Fin k → Paper.Field) {f : 𝓢(Points k,ℂ)}

def fiber (f : 𝓢(Points k,ℂ)) (x : Points k) : Set 𝓢(Bundle k,ℂ) :=
  {φ | (f x = 0 → φ = 0) ∧
    ∀ F : Functional k, Restricted F →
      F φ = f x * factor l * continuation F (Paper.euclidean x)}

lemma fiber_convex (f : 𝓢(Points k,ℂ)) (x : Points k) :
    Convex ℝ (fiber l f x) := by
  intro φ hφ ψ hψ a b _ _ hab
  constructor
  · intro he
    rw [hφ.1 he,hψ.1 he,smul_zero,smul_zero,zero_add]
  intro F hF
  rw [map_add,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_smul,
    hφ.2 F hF,hψ.2 F hF,← add_smul,← Complex.ofReal_add,hab,Complex.ofReal_one,one_smul]

lemma fiber_local (hf : TimeOrdered f) (x : Points k) :
    ∃ U ∈ 𝓝 x, ∃ g : Points k → 𝓢(Bundle k,ℂ),
      ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ fiber l f y := by
  by_cases hx : x ∈ tsupport f
  · have hc : x ∈ chamber k := hf.2 hx
    have ht := (chamber_iff _).mp hc
    obtain ⟨δ,hδ,hm⟩ := cone_margin ht
    let Y := imaginary (Paper.euclidean x)
    let U := (chamber k) ∩ Paper.euclidean ⁻¹' zone Y δ
    have hu : U ∈ 𝓝 x := inter_mem ((chamber_open k).mem_nhds hc)
      ((euclidean_cont.tendsto x) ((zone_open _ _).mem_nhds (center_mem _ hδ)))
    let g := fun y => (f y * factor l) • localTest Y δ (Paper.euclidean y)
    refine ⟨U,hu,g,(f.continuous.mul continuous_const).continuousOn.smul
      ((localTest_continuous Y hδ).comp euclidean_cont.continuousOn (fun _ h => h.2)),?_⟩
    intro y hy
    constructor
    · intro he
      simp [g,he]
    intro F hF
    rw [hF.value ((chamber_iff _).mp hy.1) (local_fits hm hδ hy.2)]
    exact map_smul F _ _
  refine ⟨(tsupport f)ᶜ,(isClosed_tsupport _).isOpen_compl.mem_nhds hx,
    fun _ => 0,continuousOn_const,?_⟩
  intro y hy
  exact ⟨fun _ => rfl,fun F _ => by rw [image_eq_zero_of_notMem_tsupport hy,map_zero,
    zero_mul,zero_mul]⟩

theorem wick_test (hf : TimeOrdered f) :
    ∃ φ : 𝓢(Bundle k,ℂ), ∀ F : Functional k, Restricted F →
      project l (continuation F) f = F φ := by
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local
    (fiber_convex l f) (fiber_local l hf)
  have h : ChargeLimit.CompactTests (⇑g) := by
    refine ⟨g.continuous,HasCompactSupport.of_support_subset_isCompact hf.1.isCompact ?_⟩
    intro x hx
    by_contra hh
    exact hx ((hg x).1 (image_eq_zero_of_notMem_tsupport hh))
  refine ⟨(h.tests volume).integral,fun F hF => ?_⟩
  rw [h.apply_integral F,project]
  exact integral_congr_ae (Eventually.of_forall fun x => ((hg x).2 F hF).symm)

end ChargeLimit.Tubes
