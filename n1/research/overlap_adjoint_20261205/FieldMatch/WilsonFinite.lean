import WilsonProjection

/-!
# A common finite vector for arbitrarily large nested least squares tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [CompleteSpace H] in
theorem wilson_stable_kernel (F : ℕ → E →ₗ[ℂ] H)
    (h : ∀ i j, i ≤ j → LinearMap.ker (F j) ≤ LinearMap.ker (F i)) :
    ∃ i, ∀ j, LinearMap.ker (F i) ≤ LinearMap.ker (F j) := by
  classical
  have ex : ∃ n : ℕ, ∃ i, Module.finrank ℂ (LinearMap.ker (F i)) = n := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  refine ⟨i,fun j => ?_⟩
  rcases le_total j i with k|k
  · exact h j i k
  have r : Module.finrank ℂ (LinearMap.ker (F i)) ≤
      Module.finrank ℂ (LinearMap.ker (F j)) := hi.trans_le (Nat.find_min' ex ⟨j,rfl⟩)
  exact (Submodule.eq_of_le_of_finrank_le (h i j k) r).ge

omit [CompleteSpace H] in
theorem wilson_finite (F : ℕ → E →ₗ[ℂ] H) (w : ℕ → H) (C : ℝ)
    (hk : ∀ i j, i ≤ j → LinearMap.ker (F j) ≤ LinearMap.ker (F i))
    (hm : ∀ i j, i ≤ j → ∀ u, ‖w i - F i u‖ ≤ ‖w j - F j u‖)
    (h : ∀ᶠ j in atTop, ∃ u, ‖w j - F j u‖ ≤ C) :
    ∃ u, ∀ j, ‖w j - F j u‖ ≤ C := by
  obtain ⟨i,hi⟩ := wilson_stable_kernel F hk
  let f := F i
  let U := LinearMap.range f
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have he (j : ℕ) (u : E) : F j (g (f.rangeRestrict u)) = F j u := by
    rw [← sub_eq_zero,← map_sub]
    apply (LinearMap.mem_ker.mp (hi j ?_))
    change f (g (f.rangeRestrict u) - u) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict u))
  have sub (j : ℕ) : ∃ u, ‖w (max j i) - F (max j i) u‖ ≤ C := by
    obtain ⟨k,⟨u,hu⟩,hk⟩ := (h.and (eventually_ge_atTop (max j i))).exists
    exact ⟨u,(hm _ k hk u).trans hu⟩
  choose u hu using sub
  let v : ℕ → U := fun j => f.rangeRestrict (u j)
  have hv (j) : v j ∈ Metric.closedBall 0 (C + ‖w i‖) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖F i (u j)‖ ≤ _
    have a := (hm _ _ (le_max_right j i) (u j)).trans (hu j)
    rw [← dist_eq_norm,dist_comm,dist_eq_norm] at a
    exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ (w i)).trans a)
  obtain ⟨x,_,r,hr,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq hv
  refine ⟨g x,fun j => ?_⟩
  have conv : Tendsto (fun k => ‖w j - F j (g (v (r k)))‖) atTop (𝓝 ‖w j - F j (g x)‖) :=
    (tendsto_const_nhds.sub (((F j).comp g).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      lim)).norm
  apply le_of_tendsto conv
  filter_upwards [hr.tendsto_atTop.eventually (eventually_ge_atTop j)] with k hk
  change ‖w j - F j (g (f.rangeRestrict (u (r k))))‖ ≤ C
  rw [he]
  exact (hm _ _ (hk.trans (le_max_left _ _)) _).trans (hu _)

#print axioms XuGap.EnergyUnits.wilson_stable_kernel
#print axioms XuGap.EnergyUnits.wilson_finite

end EnergyUnits
end XuGap
