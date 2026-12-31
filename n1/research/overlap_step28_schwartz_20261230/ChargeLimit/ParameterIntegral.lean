import ChargeLimit.SchwartzIntegral

/-! A continuous family of tests with compact parameter support
integrates to a test. The integral commutes with every continuous
linear map to a Banach space, in particular with vacuum matrix elements. -/
noncomputable section
open SchwartzKernel MeasureTheory Filter
open scoped SchwartzMap
namespace ChargeLimit
variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [SecondCountableTopology A] {μ : Measure A} [IsLocallyFiniteMeasure μ]
  {F : A → 𝓢(V,ℂ)}

structure CompactTests (F : A → 𝓢(V,ℂ)) : Prop where
  cont : Continuous F
  compact : HasCompactSupport F

namespace CompactTests
variable (h : CompactTests F)
include h

omit [SecondCountableTopology A] in
lemma bound (m : ℕ) : Integrable (fun t => sn m (F t)) μ :=
  ((continuous_sn m).comp h.cont).integrable_of_hasCompactSupport
    (h.compact.comp_left (map_zero (sn m)))

lemma tests (μ : Measure A) [IsLocallyFiniteMeasure μ] : IntegrableTests F μ := by
  refine ⟨?_,fun k n => ⟨_,h.bound (max k n),fun t => le_sn (le_max_left _ _) (le_max_right _ _) (F t)⟩⟩
  intro n x
  let L := ev (V:=V) n ⟨(0,n),Finset.mem_Iic.mpr
    (Prod.mk_le_mk.mpr ⟨Nat.zero_le _,le_rfl⟩)⟩ x
  have c : Continuous fun t => iteratedFDeriv ℝ n (F t) x := by
    refine (L.continuous.comp ((J n).continuous.comp h.cont)).congr fun t => ?_
    change (‖x‖^0 : ℝ) • iteratedFDeriv ℝ n (F t) x = _
    rw [pow_zero,one_smul]
  haveI : SecondCountableTopologyEither A (MM V n) := secondCountableTopologyEither_of_left A _
  exact c.aestronglyMeasurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma integrable (L : 𝓢(V,ℂ) →L[ℂ] E) : Integrable (fun t => L (F t)) μ :=
  integrable_clm F h.cont h.bound L

lemma apply_integral [CompleteSpace E] (L : 𝓢(V,ℂ) →L[ℂ] E) :
    L (h.tests μ).integral = ∫ t, L (F t) ∂μ :=
  (integral_clm F h.cont _ (h.tests μ).integral_apply h.bound L).symm

end CompactTests
end ChargeLimit
