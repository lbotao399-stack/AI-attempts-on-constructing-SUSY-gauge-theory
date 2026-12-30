import Recon.Proof.DilVanish1

/-! # Beside a family there is no flux (`Vanish`) -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit LatticeDag.Charges

namespace Recon.Flow

/-- **D5.** -/
theorem vanish (cut : CutFree) (ker : FluxKernel) (bound : FamilyBound) : Vanish := by
  intro T K ω cl rep L sharp dΘ cons tr N l c ℓ fam F hF u hu pu b hb
  rcases isEmpty_or_nonempty (Fin N) with em | ⟨⟨j₀⟩⟩
  · simp
  obtain ⟨cF, oF, -⟩ := hF j₀
  choose G Gc Gp Gi using fun j => ker T K ω cl rep (l j) (fam.good j)
  choose C δ ρ δ0 ρ0 hC using bound T K ω cl rep sharp dΘ N l c ℓ fam u hu
  obtain ⟨e, he⟩ := exists_shrinks (0 : E4)
  let k (μ ν : Fin 4) : Test := Decay.xT ν (partialT μ F)
  have kc (μ ν) : HasCompactSupport (k μ ν) := Van.shell_compact cF μ ν
  have k0 (μ ν) : (0 : E4) ∉ tsupport (k μ ν) := Van.shell_zero oF μ ν
  -- the shell lies in the ball of radius `ρ`
  have small (μ ν) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : E4, r⁻¹ • y ∈ tsupport (k μ ν) → ‖y‖ ≤ ρ μ ν := by
    obtain ⟨R, hR⟩ := (kc μ ν).isCompact.isBounded.exists_norm_le
    have t : Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝 (0 * R)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at t
    filter_upwards [t.eventually (gt_mem_nhds (ρ0 μ ν)), self_mem_nhdsWithin] with r a (r0 : 0 < r) y hy
    have := hR _ hy
    rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0] at this
    exact this.trans a.le
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖∑ j, c j * b j‖ ≤ ∑ μ, ∑ ν, (C μ ν * ∫ x : E4, ‖x‖ ^ (δ μ ν - 4) * ‖k μ ν x‖) * r ^ δ μ ν := by
    filter_upwards [eventually_all.2 fun j => Van.hole_dilate (fam.good j).2 cF oF, eventually_all.2 fun μ => eventually_all.2 fun ν => small μ ν,
      self_mem_nhdsWithin] with r hole sm (r0 : 0 < r)
    have sd (μ ν) : Decay.xT ν (partialT μ (dilate r F)) = dilate r (k μ ν) := Van.shell_dilate r0 μ ν F
    have free (μ ν) (j) {y : E4} (hy : y ∈ tsupport (dilate r (k μ ν))) : y ≠ 0 ∧ ∀ f ∈ tests (l j), y ∉ tsupport f := by
      refine ⟨fun e => k0 μ ν ?_, fun f hf => Set.disjoint_left.1 ((hole j).2.2 f hf) ?_⟩
      · have := Decay.dilate_support r0 _ hy
        rwa [e, smul_zero] at this
      · rw [← sd] at hy
        exact ((Decay.xT_support _ _).trans (partial_support _ _)) hy
    have eb (j) : b j = ∑ μ, ∑ ν, ∫ y : E4, G j μ ν u y * dilate r (k μ ν) y := by
      have a := Gi j (dilate r F) (hole j) u e he
      simp only [sd] at a
      refine tendsto_nhds_unique ((hb j e he).congr' ?_) a
      exact cut T ω L cons tr (l j) F (dilate r F) (fam.good j) (hF j) (hole j) u pu e he
    have int (j μ ν) : Integrable fun y : E4 => G j μ ν u y * dilate r (k μ ν) y :=
      Van.integrable_mul (Decay.dilate_compact r0 (kc μ ν)) ((Gc j μ ν u).mono fun y hy => free μ ν j hy)
    have sum : ∑ j, c j * b j = ∑ μ, ∑ ν, ∫ y : E4, (∑ j, c j * G j μ ν u y) * dilate r (k μ ν) y := by
      simp only [eb, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finset_sum _ fun j _ => (int j μ ν).const_mul (c j)]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_))
    refine Van.scaled (kc μ ν) (k0 μ ν) r0 fun y y0 hy => hC μ ν y y0 (sm μ ν y hy) (fun j => G j μ ν u y) fun j f h hf hh => ?_
    refine Gp j μ ν u y y0 (fun g hg => ?_) f h hf hh
    have sub : tsupport F ⊆ (fun x : E4 => r • x) ⁻¹' tsupport (dilate r F) :=
      closure_minimal (fun x hx => subset_tsupport _ (by rwa [mem_support, dilate_apply r0.ne', smul_smul, inv_mul_cancel₀ r0.ne', one_smul]))
        ((isClosed_tsupport _).preimage (continuous_const_smul r))
    have yF : r • r⁻¹ • y ∈ tsupport (dilate r F) := sub (((Decay.xT_support _ _).trans (partial_support _ _)) hy)
    rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul] at yF
    exact Set.disjoint_left.1 ((hole j).2.2 g hg) yF
  have lim : Tendsto (fun r : ℝ => ∑ μ, ∑ ν, (C μ ν * ∫ x : E4, ‖x‖ ^ (δ μ ν - 4) * ‖k μ ν x‖) * r ^ δ μ ν) (𝓝[>] 0) (𝓝 0) := by
    have t (μ ν) : Tendsto (fun r : ℝ => (C μ ν * ∫ x : E4, ‖x‖ ^ (δ μ ν - 4) * ‖k μ ν x‖) * r ^ δ μ ν) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (δ μ ν) (Or.inr (δ0 μ ν).le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (C μ ν * ∫ x : E4, ‖x‖ ^ (δ μ ν - 4) * ‖k μ ν x‖)
      rwa [Real.zero_rpow (δ0 μ ν).ne', mul_zero] at this
    have := tendsto_finset_sum Finset.univ fun μ _ => tendsto_finset_sum Finset.univ fun ν _ => t μ ν
    simpa using this
  exact norm_le_zero_iff.1 (ge_of_tendsto lim key)

example : CutFree → FluxKernel → FamilyBound → Vanish := vanish

end Recon.Flow
