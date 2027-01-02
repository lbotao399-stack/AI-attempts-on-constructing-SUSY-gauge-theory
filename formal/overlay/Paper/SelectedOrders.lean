import Paper.Ordered

/-! # Exact agreement for the forbidden orders

Choose a smooth cutoff before selecting periods, couplings and
sources. A *single* positive upper bound on the sharp threshold makes
both integrated denominators nonzero for every continuous action.
Neither an estimate on a local inverse nor convergence of a weight
ratio is needed for these orders. -/

namespace Paper.Axial
open MeasureTheory Occupied Matrix Filter
open scoped Matrix.Norms.L2Operator SchwartzMap ComplexOrder Topology
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section

/-- Vanishing of both normalized functions along the given sequence,
eventually at the same cutoff, uniformly in the field labels. -/
theorem selected_orders :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, IsCutoff c ∧
      ∀ (M : ℕ → ℕ+) (a β t : ℕ → ℝ), (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
      let N := fun n => M n*2*B
      ∀ F : (∀ n, GaugeField (N n*2) → ℝ), (∀ n, Continuous (F n)) →
      ∀ᶠ n in atTop,
        let w := (hardSet (N n*2) (t n)).indicator (fun U => Real.exp (-F n U))
        let G := fun U => gaussian (onSpin (N:=N n) chargeConj * overlap (opposite (N n)) (fermionLinks U))
        let V := ∫ U, (w U : ℂ) * berezin (G U) ∂gaugeMeasure (N n*2)
        (latticeIntegral (N:=N n) (β n) c (fun _ => 1) ≠ 0) ∧
        0 < V / latticeIntegral (N:=N n) (β n) c (fun _ => 1) ∧
        ∀ (Z : Matrix Field Field ℂ) (k : ℕ) (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)),
          TimeOrdered f →
          (∀ m : Fin k → Field, (∀ j, Z (l j) (m j) ≠ 0) → ¬ (4:ℤ) ∣ ∑ j, fieldChirality (m j)) →
          latticeCorrelation (N:=N n) (a n) (β n) c Z l f = 0 ∧
          (∫ U, (w U : ℂ) * berezin (G U * smearedFields (N n) (a n) Z l f U)
            ∂gaugeMeasure (N n*2)) / V = 0 := by
  obtain ⟨B₀,H⟩ := both_cutoffs
  refine ⟨B₀,fun B b => ?_⟩
  obtain ⟨ε,e,c,h,q⟩ := H B b
  obtain ⟨r,p,s⟩ := uniform_support h
  refine ⟨c,h,fun M a β t u y => ?_⟩
  intro N F g
  filter_upwards [y.eventually (gt_mem_nhds (lt_min e p))] with n d
  have l : t n ≤ min ε r := le_of_lt d
  have w := s (N n*2) (β n) (t n) (l.trans (min_le_right _ _))
  have v := relative_positive h (β n) (u n) (F n) (g n) w
  rw [expectation,relative_integral (β n) (F n) w] at v
  simp only [mul_one] at v
  refine ⟨latticeIntegral_one_ne (N n) (β n) h,v,fun Z k i f hf a' => ?_⟩
  have z := q (M n) (a n) (β n) Z k i f hf a'
  exact ⟨z.1,div_eq_zero_iff.mpr (.inl (z.2 _ (l.trans (min_le_left _ _)) (F n)))⟩

end
end Paper.Axial
