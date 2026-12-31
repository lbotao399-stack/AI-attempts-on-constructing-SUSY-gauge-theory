import WardLib.ArcTurn
import WardLib.SheetCoef
import WardLib.SheetDelta
import WardLib.SheetRay
import WardLib.SheetTrace
import WardProof.AngularDescent

noncomputable section

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix Filter Topology

/-! The descent relation for the current along `u`, on the tensors of a table (T10, `angular`). -/

namespace GoT.WardLib.SheetLimit

open Tens GoT Ward Theory SheetSpace SheetRay

/-- A functional on upstream's labels, after the turn back from `e₀` to `u`, as a probe. -/
def probe {T : Theory} {M : Model T} (Fr : Frame M) {u : XuGap.WeylPair} (hu : XuGap.spinRay u 0 = 1)
    (f : Lab T →ₗ[ℂ] ℂ) : T.Probe where
  lam := f (lab T 0 1)
  ev := f ∘ₗ LabRot.inl T ∘ₗ T.rot (gg Fr hu)⁻¹
  unit V c H := by
    have a : lab T V (-c) = 0 := LabRot.lab_eq_zero.mpr fun h => by rw [neg_neg]; exact H h
    have b : lab T (T.rot (gg Fr hu)⁻¹ V) (-c) = 0 := by rw [← act_gi, a, map_zero]
    have e : lab T (T.rot (gg Fr hu)⁻¹ V) 0 = c • lab T 0 1 := by
      rw [LabRot.lab_smul, ← sub_eq_zero, LabRot.lab_sub, ← b]; simp
    change f (lab T (T.rot (gg Fr hu)⁻¹ V) 0) = _
    rw [e, map_smul, smul_eq_mul, mul_comm]

theorem limit {T : Theory} (AD : Ward.AngularDescent) (SD : Ward.StarDescent) (hT : Core T) {M : Model T} (Fr : Frame M)
    {u : XuGap.WeylPair} (hu : XuGap.spinRay u 0 = 1) {n m : ℕ} (hn : 10 ≤ n) (hm : 10 ≤ m) (S : T.ShortDistance n m)
    (b) (hb : T.IsPrimitive b) {D : ℕ} (τ : Table S T.φb D) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ w, euc (R w) = (gg Fr hu).1.1 * euc w * (gg Fr hu).2.1ᵀ) (w η : E4) (hw : ‖w‖ = 1) (hη : ‖η‖ = 1)
    (o : ⟪w, η⟫_ℝ = 0) (f : Lab T →ₗ[ℂ] ℂ) :
    Tendsto (fun t : ℝ => f (lab T (τ.G (Real.exp (-t)) (ρ Fr hu) (dL D (e2 D w η)) +
      τ.G' (Real.exp (-t)) (ρ Fr hu) (dL D (e2 D w η)) -
      T.rot (gg Fr hu)⁻¹ (k' T • (T.dd 1 1 (Theory.vD S (Real.exp (-t)) (R w) (R η)) +
        T.δ 0 (T.bi (fun μ => Theory.zD S b μ (Real.exp (-t)) (R w) (R η)) 1 1)))) 0)) atTop (𝓝 0) := by
  obtain ⟨ab, -⟩ := SD T hT
  have pe : T.par T.φb = T.φb := (hT.φ_scalar _).2
  have up {k} (hk : 10 ≤ k) {V} (hV : V ∈ T.dim 7) : V ∈ T.dim k := hT.dim_mono (by omega) hV
  have f7 : T.φb ∈ T.dim 7 := hT.dim_mono (by omega) hT.φ_dim.2
  let P := probe Fr hu f
  have on (μ s v) : P.on (uC S μ s v) (uD S μ s v) = P.ev (uD S μ s v) := by
    rw [Probe.on, uC, SheetTrace.number_zero hT S (up hn (ab μ).1) (up hm f7) (.inl ⟨(ab μ).2.1, pe⟩),
      SheetTrace.number_zero hT S (up hn f7) (up hm (ab μ).1) (.inr ⟨pe, (ab μ).2.1⟩)]
    ring
  have nR (v : E4) (h : ‖v‖ = 1) : ‖R v‖ = 1 := by rw [R.norm_map, h]
  have oR : ⟪R w, R η⟫_ℝ = 0 := by rw [R.inner_map_map, o]
  have aR (θ) : R (arc w η θ) = arc (R w) (R η) θ := by simp [arc]
  -- one component
  have one (μ : Fin 4) : (∀ᶠ t : ℝ in atTop, DifferentiableAt ℝ
        (fun θ => P.ev (uD S μ (Real.exp (-t)) (arc (R w) (R η) θ))) 0) ∧
      Tendsto (fun t : ℝ => deriv (fun θ => P.ev (uD S μ (Real.exp (-t)) (arc (R w) (R η) θ))) 0 -
        P.ev (T.der μ (vD S (Real.exp (-t)) (R w) (R η)) + T.δ 0 (zD S b μ (Real.exp (-t)) (R w) (R η))))
        atTop (𝓝 0) := by
    obtain ⟨C, δ, r, d0, r0, H⟩ := AD T hT n m S hn hm b hb μ P
    have ev : ∀ᶠ t : ℝ in atTop, Real.exp (-t) ≤ r := by
      filter_upwards [eventually_ge_atTop (-Real.log r)] with t ht
      rw [← Real.le_log_iff_exp_le r0]; linarith
    refine ⟨?_, squeeze_zero_norm' (a := fun t => C * Real.exp (-δ * t)) ?_ ?_⟩
    · filter_upwards [ev] with t ht
      obtain ⟨d, h, -⟩ := H _ (Real.exp_pos _) ht (R w) (R η) (nR w hw) (nR η hη) oR
      simp only [on] at h
      exact h.differentiableAt
    · filter_upwards [ev] with t ht
      obtain ⟨d, h, k⟩ := H _ (Real.exp_pos _) ht (R w) (R η) (nR w hw) (nR η hη) oR
      simp only [on] at h
      rw [h.deriv]
      refine k.trans (le_of_eq ?_)
      rw [← Real.exp_mul]; congr 2; ring
    · have : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos d0)).mpr tendsto_id
      have h := (Real.tendsto_exp_atBot.comp this).const_mul C
      rw [mul_zero] at h
      exact h
  have lim := tendsto_finsetSum Finset.univ fun μ _ => ((one μ).2.const_mul (k' T * tm μ 1 1))
  simp only [mul_zero, Finset.sum_const_zero] at lim
  refine lim.congr' ?_
  have ev : ∀ᶠ t : ℝ in atTop, Real.exp (-t) ≤ S.r₀ (1 / 2) := by
    filter_upwards [eventually_ge_atTop (-Real.log (S.r₀ (1 / 2)))] with t ht
    rw [← Real.le_log_iff_exp_le (S.r₀_pos _)]; linarith
  filter_upwards [ev, eventually_all.mpr fun μ => (one μ).1] with t ht df
  have s0 := Real.exp_pos (-t)
  generalize Real.exp (-t) = s at ht df s0 ⊢
  -- the table along the circle
  let Φ : E D →ₗ[ℂ] ℂ := f ∘ₗ LabRot.inl T ∘ₗ (τ.G s (ρ Fr hu) + τ.G' s (ρ Fr hu))
  have aD : T.bi T.abar 1 1 ∈ T.dim 7 := Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (ab μ).1
  have kD : k' T • T.bi T.abar 1 1 ∈ T.dim 7 := Submodule.smul_mem _ _ aD
  have ir (V : T.L) : T.rot (gg Fr hu)⁻¹ (T.rot (gg Fr hu) V) = V := WardProof.Radial.inv_rot _ V
  have fx (g) : T.rot g T.φb = T.φb := (hT.φ_scalar g).2
  have e (θ : ℝ) : Φ (e1 D (arc w η θ)) = ∑ μ, k' T * tm μ 1 1 * P.ev (uD S μ s (arc (R w) (R η) θ)) := by
    have na := (arc_facts hw hη o θ).1
    have q := τ.eq s s0 ht (ρ Fr hu) (ρ_dim Fr hu hT) (arc w η θ) 0 na
    have c1 := (WardProof.ArcMotion.cov (S := S) hT (gg_unitary Fr hu).1 (gg_unitary Fr hu).2 (hR (arc w η θ))
      (up hn kD) (up hm f7) s).2
    have c2 := (WardProof.ArcMotion.cov (S := S) hT (gg_unitary Fr hu).1 (gg_unitary Fr hu).2 (hR (arc w η θ))
      (up hn f7) (up hm kD) s).2
    rw [fx, aR] at c1 c2
    have x1 := congrArg (T.rot (gg Fr hu)⁻¹) c1
    have x2 := congrArg (T.rot (gg Fr hu)⁻¹) c2
    rw [ir] at x1 x2
    change f (LabRot.inl T (τ.G s (ρ Fr hu) (ten D (pt (cx (arc w η θ)) 0)) +
      τ.G' s (ρ Fr hu) (ten D (pt (cx (arc w η θ)) 0)))) = _
    rw [q.1, q.2]
    change f (LabRot.inl T (S.dAt (T.rot (gg Fr hu)⁻¹ (k' T • T.bi T.abar 1 1)) T.φb s (arc w η θ) +
      S.dAt T.φb (T.rot (gg Fr hu)⁻¹ (k' T • T.bi T.abar 1 1)) s (arc w η θ))) = _
    rw [← x1, ← x2, ← map_add]
    change P.ev _ = _
    simp only [ShortDistance.dAt, uD, Theory.bi, map_smul, map_sum, map_add, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have h1 : HasDerivAt (fun θ => Φ (e1 D (arc w η θ))) (Φ (dL D (e2 D w η))) 0 :=
    ((LinearMap.toContinuousLinearMap Φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (arc_e1' D w η)
  have h2 := HasDerivAt.sum (u := Finset.univ) fun μ _ => ((df μ).hasDerivAt.const_mul (k' T * tm μ 1 1))
  have key := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => by
    simpa only [Finset.sum_apply] using e θ))
  have l : f (lab T (τ.G s (ρ Fr hu) (dL D (e2 D w η)) + τ.G' s (ρ Fr hu) (dL D (e2 D w η)) -
      T.rot (gg Fr hu)⁻¹ (k' T • (T.dd 1 1 (vD S s (R w) (R η)) +
        T.δ 0 (T.bi (fun μ => zD S b μ s (R w) (R η)) 1 1)))) 0) =
      Φ (dL D (e2 D w η)) - P.ev (k' T • (T.dd 1 1 (vD S s (R w) (R η)) +
        T.δ 0 (T.bi (fun μ => zD S b μ s (R w) (R η)) 1 1))) := by
    change f (LabRot.inl T (_ - _)) = _
    rw [map_sub, map_sub]; rfl
  rw [l, key, map_smul]
  simp only [Theory.dd, Theory.bi, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, smul_eq_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

end GoT.WardLib.SheetLimit
