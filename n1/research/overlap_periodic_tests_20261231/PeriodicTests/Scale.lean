import PeriodicTests.Corners
import PeriodicTests.Outer

/-! Homogeneity after both applications of Baire category. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open Set LatticeDag.Compact

variable {k : ℕ} (D : Fin k → Submodule ℂ Test)

/-- Variant of LatticeDag.ChargeWitness.scale for a bound that holds only eventually
for each single test. Choose the positive perturbation before choosing the cutoff. -/
theorem scale_tail (Λ : ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ) (p : Seminorm ℂ Test)
    {δ M : ℝ} (δ0 : 0 < δ) (h : ∀ f : Fin k → Test, (∀ j, f j ∈ D j ∧ p (f j) < δ) →
      ∀ᶠ N in atTop, ‖Λ N f‖ ≤ M)
    (f : Fin k → Test) (hf : ∀ j, f j ∈ D j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ‖Λ N f‖ ≤ (δ⁻¹) ^ k * M * ∏ j, p (f j) + η := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ‖Λ N f‖ ≤ (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε) := fun ε ε0 => by
    set a : Fin k → ℝ := fun j => (p (f j) + ε) * δ⁻¹
    have a0 : ∀ j, 0 < a j := fun j => mul_pos (add_pos_of_nonneg_of_pos (apply_nonneg p _) ε0) (inv_pos.2 δ0)
    have e : f = fun j => ((a j : ℝ) : ℂ) • (((a j)⁻¹ : ℝ) : ℂ) • f j := by
      funext j
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (a0 j).ne', Complex.ofReal_one, one_smul]
    have b := h (fun j => (((a j)⁻¹ : ℝ) : ℂ) • f j) fun j => ⟨(D j).smul_mem _ (hf j), by
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (a0 j).le), inv_mul_lt_iff₀ (a0 j)]
      have : a j * δ = p (f j) + ε := by simp only [a]; field_simp
      rw [this]; linarith⟩
    filter_upwards [b] with N bN
    have pr : ∏ j, a j = (δ⁻¹) ^ k * ∏ j, (p (f j) + ε) := by
      simp only [a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    conv_lhs => rw [e]
    rw [MultilinearMap.map_smul_univ (Λ N) (fun j => ((a j : ℝ) : ℂ)) (fun j => (((a j)⁻¹ : ℝ) : ℂ) • f j), norm_smul, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (a0 _).le]
    rw [pr]
    calc _ ≤ ((δ⁻¹) ^ k * ∏ j, (p (f j) + ε)) * M := mul_le_mul_of_nonneg_left bN (by
          rw [← pr]; exact Finset.prod_nonneg fun j _ => (a0 j).le)
      _ = _ := by ring
  let A (ε : ℝ) := (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε)
  have t : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) :=
    ((show Continuous A from by unfold A; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have near := t.eventually_lt_const (lt_add_of_pos_right (A 0) hη)
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, kε⟩ := (pos.and near).exists
  filter_upwards [key ε hε] with N hN
  exact hN.trans (by simpa [A] using kε.le)

/-- The first seminorm binds the limiting values at all large periods. The second
binds all tests at each fixed large period from an inner cutoff onwards. -/
theorem two_orders (Λ : ℕ → ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (hD : ∀ j, IsClosed (D j : Set Test)) (hc : ∀ i N, Continuous (Λ i N)) (h : BoundedReadings D Λ) :
    ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
      (∀ f, (∀ j, f j ∈ D j) → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖Λ i N f‖ ≤ A * semi s f + η) ∧
      InnerBound D Λ i := by
  have b := inner_bound D Λ hD hc h
  obtain ⟨S, hS, M, h⟩ := outer_box D hD Λ h b
  obtain ⟨U, hU, h0⟩ := center_box D hS
  obtain ⟨s, δ, hδ, hs⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).mp hU
  let B := ∑ _s : Finset (Fin k), M
  refine ⟨(δ⁻¹) ^ k * |B|, s, by positivity, ?_⟩
  filter_upwards [h, b] with i hi bi
  refine ⟨fun f hf _ hη => scale_tail D (Λ i) (s.sup (schwartzSeminormFamily ℂ E4 ℂ)) hδ
    (fun g hg => (h0 (Λ i) M hi g fun j => ⟨(hg j).1, hs ?_⟩).mono
      fun _ hn => hn.trans (le_abs_self B)) f hf hη, bi⟩
  rw [Seminorm.mem_ball, sub_zero]
  exact (hg j).2

end PeriodicTests

#print axioms PeriodicTests.scale_tail
#print axioms PeriodicTests.two_orders
