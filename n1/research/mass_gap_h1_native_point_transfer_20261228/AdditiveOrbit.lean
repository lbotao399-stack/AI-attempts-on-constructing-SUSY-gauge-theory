import D4Bridge.LocalTranslate

/-! Propagate a neighborhood of invariance by subdividing any displacement into equal steps. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {T : ℂ → Module.End ℂ V} (tz : T 0 = 1) (ta : ∀ z w, T (z+w) = T z * T w)

include tz ta in
theorem translate_global (S : Submodule ℂ V)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ∀ u ∈ S, T z u ∈ S) (w : ℂ) :
    ∀ u ∈ S, T w u ∈ S := by
  have a : Tendsto (fun n : ℕ => w / (n:ℂ)) atTop (𝓝 0) := by
    have e := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat 1)).const_mul w
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_zero,mul_zero,one_mul,Complex.ofReal_inv,div_eq_mul_inv] using e
  obtain ⟨n,p,k⟩ := ((eventually_gt_atTop (0:ℕ)).and (a.eventually h)).exists
  intro u hu
  have step (m : ℕ) : T (m • (w/(n:ℂ))) u ∈ S := by
    induction m with
    | zero => simpa [tz] using hu
    | succ m ih =>
      rw [succ_nsmul',ta,Module.End.mul_apply]
      exact k _ ih
  have e : n • (w / (n:ℂ)) = w := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast p.ne')]
  exact e ▸ step n

include tz ta in
theorem open_orbit_span {O : Set ℂ} (ho : IsOpen O) (e : O.Nonempty) (v : V)
    (P : Submodule ℂ V) [FiniteDimensional ℂ P] (h : ∀ z ∈ O, T z v ∈ P) :
    ∀ z, T z v ∈ P := by
  let S := Submodule.span ℂ ((fun z => T z v) '' O)
  have a : S ≤ P := Submodule.span_le.mpr (by rintro _ ⟨z,hz,rfl⟩; exact h z hz)
  letI := Submodule.finiteDimensional_of_le a
  have b := uniform_translate T S (open_translate ta ho v)
  obtain ⟨w,hw⟩ := e
  intro z
  have m : T w v ∈ S := Submodule.subset_span (Set.mem_image_of_mem _ hw)
  have j := translate_global tz ta S b (z-w) _ m
  rw [← Module.End.mul_apply,← ta,sub_add_cancel] at j
  exact a j

#print axioms XuGap.NativeSchwartz.translate_global
#print axioms XuGap.NativeSchwartz.open_orbit_span
end XuGap.NativeSchwartz
