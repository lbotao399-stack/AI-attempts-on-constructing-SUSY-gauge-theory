import TargetChargedProduct.Collapse

/-! Even the other eigenvalue staying exactly one does not guarantee a nonsingular normalization. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

/-- Each step tends to the identity. There is no uniform late-interval
bound of the required strength. -/
theorem example_local : Tendsto exampleBlock atTop (𝓝 1) := by
  have hp : Tendsto growthFactor atTop (𝓝 1) := by
    have h := (price_limit.inv_tendsto_atTop).const_add (1 : ℝ)
    rw [add_zero] at h
    refine h.congr fun n => ?_
    change 1 + (price n)⁻¹ = price (n+1) / price n
    field_simp [(price_pos n).ne']
    unfold price
    push_cast
    ring
  have ha : Tendsto plusEntry atTop (𝓝 1) := by
    simpa only [show ((1:ℝ)+1)/2 = 1 by norm_num] using! (hp.add_const 1).div_const 2
  have hb : Tendsto offEntry atTop (𝓝 0) := by
    simpa only [sub_self,zero_div] using! (hp.sub_const 1).div_const 2
  have a : Tendsto (fun i => (plusEntry i : ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_one] using! (Complex.continuous_ofReal.tendsto _).comp ha
  have b : Tendsto (fun i => (offEntry i : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using! (Complex.continuous_ofReal.tendsto _).comp hb
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro k
  fin_cases i <;> fin_cases k <;> first | exact a | exact b

theorem no_shape :
    ¬ Tendsto (comparison exampleBlock (plusEntry+offEntry)) late (𝓝 1) := by
  intro h
  have hc : Tendsto (drift price (plusEntry+offEntry)) late (𝓝 0) := by
    simp_rw [show drift price (plusEntry+offEntry) = fun _ => 0 from funext zero_drift]
    exact tendsto_const_nhds
  have hm (i : ℕ) : 0 < (plusEntry + offEntry) i := by
    rw [Pi.add_apply,plus_value]
    exact plus_pos _
  have reg (i : ℕ) : (exampleBlock i).det ≠ 0 := by
    rw [example_det]
    exact Complex.ofReal_ne_zero.mpr (plus_pos _).ne'
  obtain ⟨_,ne,t⟩ := normalized_limit price_pos hm reg hc h
  exact ne (no_limit (q := id) tendsto_id t)

theorem scalar_insufficient :
    (∀ n, price n / logSize exampleScales n = slope) ∧
    (∀ i, plusEntry i + offEntry i ∈ Set.Icc (3/4:ℝ) (5/4) ∧
      plusEntry i - offEntry i ∈ Set.Icc (3/4:ℝ) (5/4)) ∧
    (∀ u, drift price (plusEntry+offEntry) u = 0) ∧
    Tendsto exampleBlock atTop (𝓝 1) ∧
    (¬ Tendsto (comparison exampleBlock (plusEntry+offEntry)) late (𝓝 1)) ∧
    (∀ q : ℕ → ℕ, Tendsto q atTop atTop → ∀ D : Plane,
      Tendsto (normalizedProduct exampleBlock price ∘ q) atTop (𝓝 D) → D.det = 0) :=
  ⟨exact_slope,allowed,zero_drift,example_local,no_shape,fun _ h _ t => no_limit h t⟩

#print axioms TargetReconstruction.ShortTest.Charged.scalar_insufficient

end
end TargetReconstruction.ShortTest.Charged
