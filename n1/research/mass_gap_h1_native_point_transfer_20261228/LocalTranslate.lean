import D4Bridge.FiniteRestriction

/-! A finite orbit span on a nonempty open parameter set contains the entire additive orbit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {T : ℂ → Module.End ℂ V} (tz : T 0 = 1) (ta : ∀ z w, T (z+w) = T z * T w)

include ta in
theorem open_translate {O : Set ℂ} (ho : IsOpen O) (x : V) :
    let S := Submodule.span ℂ ((fun z => T z x) '' O)
    ∀ u ∈ S, ∀ᶠ z in 𝓝 (0:ℂ), T z u ∈ S := by
  intro S u hu
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨w,hw,rfl⟩ := h
    have p : Tendsto (fun z => z+w) (𝓝 (0:ℂ)) (𝓝 w) := by
      simpa using ((show Continuous (fun z : ℂ => z+w) by fun_prop).tendsto 0)
    filter_upwards [p.eventually (ho.eventually_mem hw)] with z hz
    exact Submodule.subset_span ⟨z+w,hz,by simp only [ta,Module.End.mul_apply]⟩
  | zero => exact Eventually.of_forall fun z => by simp
  | add u v _ _ h k =>
    filter_upwards [h,k] with z p q
    rw [map_add]
    exact S.add_mem p q
  | smul c v _ h =>
    filter_upwards [h] with z p
    rw [map_smul]
    exact S.smul_mem c p

theorem uniform_translate (T : ℂ → Module.End ℂ V) (S : Submodule ℂ V)
    [FiniteDimensional ℂ S] (h : ∀ u ∈ S, ∀ᶠ z in 𝓝 (0:ℂ), T z u ∈ S) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ u ∈ S, T z u ∈ S := by
  let b := Module.finBasis ℂ S
  filter_upwards [eventually_all.mpr (fun i => h _ (b i).property)] with z p
  intro w hw
  let u : S := ⟨w,hw⟩
  have eq := congrArg S.subtype (b.sum_repr u)
  rw [map_sum] at eq
  change T z (S.subtype u) ∈ S
  rw [← eq,map_sum]
  exact S.sum_mem fun i _ => by rw [map_smul,map_smul]; exact S.smul_mem _ (p i)

#print axioms XuGap.NativeSchwartz.open_translate
#print axioms XuGap.NativeSchwartz.uniform_translate
end XuGap.NativeSchwartz
