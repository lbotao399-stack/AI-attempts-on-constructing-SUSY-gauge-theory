import WardDag.MeanWardLimit
import WardDag.RadialRules
import WardDag.StarDescent
import WardLib.PowerBound

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Theory PowerBound

theorem WardProof.MeanWardLimit.sph : (volume : Measure E4).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero (by simp) ?_
  exact (Metric.measure_ball_pos volume (0 : E4) one_pos).ne'

/-- **N11 follows from N5, N10.** -/
theorem WardProof.MeanWardLimit (h5 : Ward.RadialRules) (h10 : Ward.StarDescent) : Ward.MeanWardLimit := by
  intro T hT n m S c M hn hm hM μ P
  have ha := (h10 T hT).1
  have φd := hT.φ_dim.2
  have φ0 : T.δ 0 T.φb = 0 := (hT.chiral 0).2
  have φp : T.par T.φb = T.φb := (hT.φ_scalar _).2
  have r5 (k l : ℕ) (hk : k + 2 ≤ n) (hl : l + 2 ≤ m) (V W : T.L) (hV : V ∈ T.dim k) (hW : W ∈ T.dim l) :=
    h5 T hT k l n m S hk hl V hV W hW
  have E1 := small ((r5 7 6 (by omega) (by omega) _ _ (ha μ).1 φd).2.1 0).1 P
  have E2 := small ((r5 6 7 (by omega) (by omega) _ _ φd (ha μ).1).2.1 0).1 P
  have E3 := small ((r5 6 6 (by omega) (by omega) _ _ φd φd).2.2 μ) P
  obtain ⟨C, δ, r, hδ, hr, h⟩ := (E1.add E2).add E3.neg
  refine ⟨C, δ, min r (S.r₀ (1 / 2)), hδ, lt_min hr (S.r₀_pos _), fun s s0 hs w₀ _ => ?_⟩
  have hs1 := hs.trans (min_le_left _ _)
  have hs2 := hs.trans (min_le_right _ _)
  let σ := (volume : Measure E4).toSphere
  let g (w : Metric.sphere (0 : E4) 1) : ℂ := P.ev (T.δ 0 (S.dAt (T.abar μ) T.φb s w)) +
    P.ev (T.δ 0 (S.dAt T.φb (T.abar μ) s w)) - P.ev (T.der μ (S.dAt T.φb T.φb s w))
  have dn {k : ℕ} (hk : k ≤ n) {V} (h : V ∈ T.dim k) := hT.dim_mono hk h
  have dm {k : ℕ} (hk : k ≤ m) {V} (h : V ∈ T.dim k) := hT.dim_mono hk h
  have cont (V W) (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (ℓ : T.L →ₗ[ℂ] ℂ) :
      Continuous fun w : Metric.sphere (0 : E4) 1 => ℓ (S.dAt V W s w) := by
    refine (S.continuous (1 / 2) V hV W hW ℓ).2.comp_continuous
      (f := fun w : Metric.sphere (0 : E4) 1 => ((s / 2) • (w : E4), -((s / 2) • (w : E4)))) (by fun_prop) fun w => ?_
    have nw : ‖(w : E4)‖ = 1 := by simp
    have dd : dist ((s / 2) • (w : E4)) (-((s / 2) • (w : E4))) = s := by
      rw [dist_eq_norm, sub_neg_eq_add, ← add_smul, norm_smul, nw]
      simp [abs_of_pos s0]
    have hh : ‖(s / 2) • (w : E4)‖ = s / 2 := by
      rw [norm_smul, nw, mul_one, Real.norm_of_nonneg (by positivity)]
    refine ⟨fun e => ?_, ?_, ?_, ?_⟩
    · have := dist_eq_zero.mpr e
      simp only at this; linarith
    · simpa only [dd] using hs2
    · simp only [dd, hh]; linarith
    · simp only [dd, hh, norm_neg]; linarith
  have int (V W) (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (ℓ : T.L →ₗ[ℂ] ℂ) :
      Integrable (fun w : Metric.sphere (0 : E4) 1 => ℓ (S.dAt V W s w)) ((σ Set.univ)⁻¹ • σ) :=
    ((cont V W hV hW ℓ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure (ENNReal.inv_ne_top.mpr MeanWardLimit.sph)
  have eq : P.on ((fun _ _ => (0 : ℂ)) s w₀) (T.δ 0 (M s (T.abar μ) T.φb + M s T.φb (T.abar μ)) - T.der μ (M s T.φb T.φb)) =
      ⨍ w, g w ∂σ := by
    have a1 := hM.mean s s0 hs2 _ (dn (by omega) (ha μ).1) _ (dm (by omega) φd) (P.ev ∘ₗ T.δ 0)
    have a2 := hM.mean s s0 hs2 _ (dn (by omega) φd) _ (dm (by omega) (ha μ).1) (P.ev ∘ₗ T.δ 0)
    have a3 := hM.mean s s0 hs2 _ (dn (by omega) φd) _ (dm (by omega) φd) (P.ev ∘ₗ T.der μ)
    have i1 := int _ _ (dn (by omega) (ha μ).1) (dm (by omega) φd) (P.ev ∘ₗ T.δ 0)
    have i2 := int _ _ (dn (by omega) φd) (dm (by omega) (ha μ).1) (P.ev ∘ₗ T.δ 0)
    have i3 := int _ _ (dn (by omega) φd) (dm (by omega) φd) (P.ev ∘ₗ T.der μ)
    simp only [LinearMap.comp_apply] at a1 a2 a3 i1 i2 i3
    simp only [Probe.on, mul_zero, zero_add, map_sub, map_add, a1, a2, a3, average, g]
    erw [integral_sub (i1.add i2) i3, integral_add i1 i2]
  rw [eq]
  haveI : NeZero σ := ⟨fun e => MeanWardLimit.sph (by change σ Set.univ = 0; rw [e]; rfl)⟩
  refine (norm_integral_le_of_norm_le_const (μ := (σ Set.univ)⁻¹ • σ) (C := C * s ^ δ) (Eventually.of_forall fun w => ?_)).trans (by simp)
  have nw : ‖(w : E4)‖ = 1 := by simp
  obtain ⟨η, hη, ho⟩ : ∃ η : E4, ‖η‖ = 1 ∧ ⟪(w : E4), η⟫_ℝ = 0 := by
    refine ⟨!₂[-(w : E4) 1, (w : E4) 0, -(w : E4) 3, (w : E4) 2], ?_, ?_⟩
    · refine Eq.trans ?_ nw
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      simp
      ring
    · simp [PiLp.inner_apply, Fin.sum_univ_four]
      ring
  refine le_of_eq_of_le (congrArg _ ?_) (h s s0 hs1 w η nw hη ho)
  have pa : T.par (T.abar μ) = -T.abar μ := (ha μ).2.1
  have qa : T.δ 0 (T.abar μ) = T.der μ T.φb := (ha μ).2.2
  simp only [g, pa, qa, φ0, φp, Probe.on, ShortDistance.cAt, ShortDistance.dAt,
    map_add, map_sub, map_neg, map_zero, LinearMap.neg_apply, LinearMap.zero_apply]
  ring

end GoT
