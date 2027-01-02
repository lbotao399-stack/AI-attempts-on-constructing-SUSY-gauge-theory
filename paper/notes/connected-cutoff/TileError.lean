import SpatialTile
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Schwartz estimates uniform in the position of the translated cell.
Differentiate in the test variable first, then use the compact-parameter
Lipschitz bound between inverse scale zero and the actual inverse scale. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paper
open Filter Set
open scoped Topology ContDiff SchwartzMap
noncomputable section

private theorem tile_param_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X → Space → ℂ) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : X × Space => iteratedFDeriv ℝ m (g p.1) p.2) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Space ℂ).symm.contDiff.comp hg
  | succ m ih =>
    let h := fun p : X × Space => iteratedFDeriv ℝ m (g p.1)
    have hh : ContDiff ℝ ∞ (Function.uncurry h) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have hd : ContDiff ℝ ∞ (fun p : X × Space => fderiv ℝ (h p) p.2) :=
      hh.fderiv contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Space) ℂ).symm.contDiff.comp hd

private theorem tile_profile_compact {t : ℝ → ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (hp : HasCompactSupport φ) :
    IsCompact (tsupport (chargeProfile t φ 0)) := by
  obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨B,hB⟩ := hp.exists_bound_of_continuousOn (f:=id) continuousOn_id
  let c := max A B
  let K := Set.Icc (fun _ : Fin 4 => -c) (fun _ => c)
  have hc : IsCompact K := isCompact_Icc
  refine (hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  intro x hx
  have h := chargeProfile_support (t:=t) (b:=φ) (A:=A) (B:=B) hA hB 0 hx
  have he (i : Fin 4) : |x i| ≤ c := by
    refine Fin.lastCases (h.1.trans (le_max_left _ _)) (fun j => ?_) i
    exact (show |x j.castSucc| ≤ B by simpa using h.2 j).trans (le_max_right _ _)
  exact ⟨x.ofLp,⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩,rfl⟩

private theorem tile_param_bound (g : (ℝ × (Fin 3 → ℝ)) → Space → ℂ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (h0 : ∀ v, g (0,v) = 0)
    {K : Set Space} (hK : IsCompact K) (u : ℝ) (k m : ℕ) :
    ∃ C : ℝ, ∀ (v : Fin 3 → ℝ), ‖v‖ ≤ u → ∀ r : ℝ, 1 ≤ r →
      ∀ f : 𝓢(Space,ℂ), ⇑f = g (r⁻¹,v) → tsupport f ⊆ K →
        r * SchwartzMap.seminorm ℂ k m f ≤ C := by
  have hc := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_closedBall (0 : Fin 3 → ℝ) u)).prod hK
  have hj : ContDiff ℝ 1 (fun p : (ℝ × (Fin 3 → ℝ)) × Space =>
      iteratedFDeriv ℝ m (g p.1) p.2) := (tile_param_jet g hg m).of_le (by simp)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hj.locallyLipschitz.locallyLipschitzOn
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine ⟨|A|^k * L,fun v hv r hr f he hf => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  rw [mul_comm,← le_div_iff₀ hr']
  refine SchwartzMap.seminorm_le_bound ℂ k m f (by positivity) fun x => ?_
  by_cases hx : x ∈ K
  · have hv' : v ∈ Metric.closedBall (0 : Fin 3 → ℝ) u := by
      rwa [Metric.mem_closedBall,dist_zero_right]
    have hi : r⁻¹ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ hr⟩
    have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have h := hL.dist_le_mul (x:=((r⁻¹,v),x)) (y:=((0,v),x))
      ⟨⟨hi,hv'⟩,hx⟩ ⟨⟨hz,hv'⟩,hx⟩
    dsimp only at h
    rw [h0,iteratedFDeriv_zero,Pi.zero_apply,dist_zero_right,dist_prod_same_right,
      dist_prod_same_right,dist_zero_right,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)] at h
    rw [he,mul_div_assoc,div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hA x hx).trans (le_abs_self A)) k)
      h (norm_nonneg _) (by positivity)
  · have he' : iteratedFDeriv ℝ m f x = 0 := by
      by_contra hn
      exact hx (hf (support_iteratedFDeriv_subset m hn))
    rw [he',norm_zero,mul_zero]
    positivity

theorem tile_error_bound {t : ℝ → ℝ} {φ b : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
    (hp : HasCompactSupport φ) (hpp : ContDiff ℝ ∞ φ)
    (_hb : HasCompactSupport b) (hbb : ContDiff ℝ ∞ b) (u : ℝ) (k m : ℕ) :
    ∃ C : ℝ, ∀ (v : Fin 3 → ℝ), ‖v‖ ≤ u → ∀ r : ℝ, 1 ≤ r → ∀ f : 𝓢(Space,ℂ),
      (∀ x, f x = (t (x 3) : ℂ) * φ (fun j : Fin 3 => x j.castSucc) *
        ((b (v + r⁻¹ • (fun j : Fin 3 => x j.castSucc)) : ℂ) - b v)) →
      r * SchwartzMap.seminorm ℂ k m f ≤ C := by
  let Y := fun x : Space => fun j : Fin 3 => x j.castSucc
  let g := fun p : ℝ × (Fin 3 → ℝ) => fun x : Space =>
    chargeProfile t φ 0 x * ((b (p.2 + p.1 • Y x) : ℂ) - b p.2)
  have hY : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun j =>
    (EuclideanSpace.proj j.castSucc : Space →L[ℝ] ℝ).contDiff
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    have hv : ContDiff ℝ ∞ (fun p : (ℝ × (Fin 3 → ℝ)) × Space => p.1.2) :=
      contDiff_snd.comp contDiff_fst
    have ha : ContDiff ℝ ∞ (fun p : (ℝ × (Fin 3 → ℝ)) × Space => p.1.1) :=
      contDiff_fst.comp contDiff_fst
    exact ((chargeProfile_smooth htt hpp 0).comp contDiff_snd).mul
      ((Complex.ofRealCLM.contDiff.comp (hbb.comp (hv.add (ha.smul (hY.comp contDiff_snd))))).sub
        (Complex.ofRealCLM.contDiff.comp (hbb.comp hv)))
  have h0 (v : Fin 3 → ℝ) : g (0,v) = 0 := by funext x; simp [g]
  obtain ⟨C,hC⟩ := tile_param_bound g hg h0 (tile_profile_compact ht hp) u k m
  refine ⟨C,fun v hv r hr f hf => ?_⟩
  have he : ⇑f = g (r⁻¹,v) := by funext x; simp [hf,g,Y,chargeProfile]
  refine hC v hv r hr f he (closure_minimal (fun x hx => ?_) (isClosed_tsupport _))
  apply subset_tsupport
  intro hz
  exact hx (by rw [he]; simp [g,hz])

end
end Paper
