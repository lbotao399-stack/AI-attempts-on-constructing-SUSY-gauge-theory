-- SPDX-License-Identifier: Apache-2.0
import YM.Extra.MULTISOURCE_TRAJECTORIES.BirthBounds
import YM.Work.D01
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Wilson Lattice Filter Extra.Trajectories
open scoped BigOperators Topology

/-- Uniform in the full compact gauge field, the anchor and every physical
period, with the original terminal calibration and its threshold factors. -/
theorem registered_cylinder_bound {G : Gauge} (C : Family G) (h : C.Makes)
    (d : ℕ) (A ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ p (v : C.label d), ‖v‖ ≤ A →
      ∀ x (U : Config G (C.side N p)), ‖C.O N p v x U‖ ≤
        (C.S.a N ^ d)⁻¹ * (K * ((Real.sqrt (C.path.levels.clock.hatBeta N)) ^ degree C d *
          Real.exp (ε * C.S.scale N))) := by
  obtain ⟨k, hk, hb⟩ := places_uniform C d
  let card := (Fintype.card (C.labels.level d).Index : ℝ)
  have hc : 0 ≤ card := Nat.cast_nonneg _
  refine ⟨k * card, mul_nonneg hk hc, ?_⟩
  filter_upwards [Work.D01.terminal_ball C h d A ε he] with N hN
  intro p v hv x U
  let z := (C.factory d N p).terminal.symm v
  let t := C.path.levels.clock.threshold N
  have ht : 0 < t := (C.path.levels.budget N).threshold_pos
  have ht' : t ≤ 1 := C.path.levels.fits.smallField N
  have htβ : t⁻¹ ≤ Real.sqrt (C.path.levels.clock.hatBeta N) := by
    have hm : 1 ≤ C.path.levels.clock.monitor N := Real.one_le_exp (sq_nonneg _)
    change (_⁻¹ * C.path.levels.clock.monitor N)⁻¹ ≤ _
    rw [mul_inv_rev, inv_inv]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hm)).2 hm)
  have hz : (C.labels.level d).coeffSize z ≤ card * Real.exp (ε * C.S.scale N) := by
    calc
      _ ≤ card * ‖z‖ := by
        simpa only [Labels.Frame.coeffSize, card, nsmul_eq_mul] using
          Pi.sum_norm_apply_le_norm (G := fun _ : (C.labels.level d).Index => ℂ) z
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN p v hv) hc
  have hscaled := (scaled_size C z ht ht').trans
    (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ht.le) htβ _) hz
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  change ‖((C.S.a N : ℂ)^d)⁻¹ • (C.localSection d).places ((C.labels.level d).scaled t⁻¹ z) x U‖ ≤ _
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (C.S.a_pos N)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (C.S.a_pos N).le d))
  exact (hb _ x _ U).trans ((mul_le_mul_of_nonneg_left hscaled hk).trans_eq (by ring))

/-- The entire cylinder grows at most by its canonical mesh power and any
positive power loss. The cutoff threshold is uniform in the volume label. -/
theorem registered_cylinder_mesh {G : Gauge} (C : Family G) (h : C.Makes)
    (d : ℕ) (A ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ p (v : C.label d), ‖v‖ ≤ A →
      ∀ x (U : Config G (C.side N p)), ‖C.O N p v x U‖ ≤
        (C.S.a N ^ d)⁻¹ * (K * Real.exp (ε * C.S.scale N)) := by
  obtain ⟨K, hK, hb⟩ := registered_cylinder_bound C h d A (ε/2) (half_pos he)
  let L := C.path.levels.clock.bar + |G.slopeConstant|
  have hL : 0 ≤ L := add_nonneg C.path.levels.clock.bar_pos.le (abs_nonneg _)
  refine ⟨K * L ^ degree C d, mul_nonneg hK (pow_nonneg hL _), ?_⟩
  have hg := ((tendsto_exp_mul_div_rpow_atTop (degree C d : ℝ) (ε/2)
    (half_pos he)).comp C.S.divergent).eventually_ge_atTop 1
  filter_upwards [hb, hg, C.S.divergent.eventually_ge_atTop 1] with N hN hgN hs
  have hp : 0 < C.S.scale N := lt_of_lt_of_le zero_lt_one hs
  have hexp : (C.S.scale N) ^ degree C d ≤ Real.exp ((ε/2) * C.S.scale N) := by
    change 1 ≤ Real.exp ((ε/2) * C.S.scale N) / (C.S.scale N) ^ (degree C d : ℝ) at hgN
    rwa [Real.rpow_natCast, one_le_div (pow_pos hp _)] at hgN
  have hbnd : Real.sqrt (C.path.levels.clock.hatBeta N) ≤ L * C.S.scale N := by
    apply (Real.sqrt_le_self_iff.mpr (Or.inr (C.path.levels.fits.delayed N).le)).trans
    change C.path.levels.clock.bar + G.slopeConstant * C.S.scale N ≤
      (C.path.levels.clock.bar + |G.slopeConstant|) * C.S.scale N
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right C.path.levels.clock.bar_pos.le hs)
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
  have hpwr := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbnd (degree C d)
  rw [mul_pow] at hpwr
  intro p v hv x U
  apply (hN p v hv x U).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (C.S.a_pos N).le d))
  calc
    _ ≤ K * ((L ^ degree C d * Real.exp ((ε/2) * C.S.scale N)) *
        Real.exp ((ε/2) * C.S.scale N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hpwr.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg hL _))) (Real.exp_pos _).le) hK
    _ = _ := by rw [mul_assoc (L ^ _), ← Real.exp_add]; ring_nf

end YM.OctoberReview
#print axioms YM.OctoberReview.registered_cylinder_bound

#print axioms YM.OctoberReview.registered_cylinder_mesh
