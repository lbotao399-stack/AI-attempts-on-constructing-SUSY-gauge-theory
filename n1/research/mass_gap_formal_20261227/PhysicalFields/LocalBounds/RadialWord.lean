import LocalBounds.RadialTests
/-! Equivalence with the radial Wilson conditions. For the unit
band the restored exponent may always be taken to be zero. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}
variable {Y : ℝ → ℕ → H →L[ℂ] H} {R : ℝ → ℕ → Ops D} {J : Set ℕ}

theorem Compose.integer_approx_of_word (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (Y t))
    (B : WilsonWord (OpH)) (h : integerRestored s R n B.field) : integerApprox Y := by
  let L : (OpH) →ₗ[ℂ] (ℕ → OpH) :=
    LinearMap.pi fun k => (restoreBand s n ((k:ℝ)+1)).toLinearMap
  obtain ⟨S,fin,C,δ,hδ,tail⟩ := word_width B
  refine ⟨S.map L,inferInstance,|C| * 2^(n+n),δ,n+n,by positivity,hδ,?_⟩
  filter_upwards [tail,eventually_ge_atTop 0] with t ht ha
  obtain ⟨x,hx,err⟩ := ht
  refine ⟨L x,⟨x,hx,rfl⟩,by positivity,fun k => ?_⟩
  have he : 0 < (k:ℝ)+1 := by positivity
  have eq := (band_restored_iff he (fun t ht => lim t ht k)).mp (h k) t ha
  let P := restoreBand s n ((k:ℝ)+1)
  change ‖Y t k - P x‖ ≤ _
  rw [← eq,← map_sub]
  calc
    _ ≤ ‖P‖ * ‖B.field t - x‖ := P.le_opNorm _
    _ ≤ (2 * (1+(k:ℝ)))^(n+n) * (|C| * Real.exp (-δ*t)) :=
      mul_le_mul ((restore_band_cost s n he.le).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _))
        (err.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
          (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem Compose.radial_integer_word (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (Y t)) (bnd : boundedWindows Y n)
    (meas : ∀ k, StronglyMeasurable (fun t => Y t k)) :
    radialTests s univ R ↔ ∃ (d : ℕ) (B : WilsonWord (OpH)), integerRestored s R d B.field := by
  rw [radial_all_iff lim]
  exact ⟨integer_word pos lim bnd meas,fun ⟨_,B,h⟩ => integer_approx_of_word lim B h⟩

omit [CompleteSpace H] in
theorem Compose.unit_band_local (bnd : boundedWindows Y n)
    (meas : StronglyMeasurable (fun t => Y t 0)) (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => Y t 0) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  obtain ⟨C,hC⟩ := bnd b hb
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc (0:ℝ) b) volume :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  apply hi.mono' meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [Nat.cast_zero,add_zero,one_pow,mul_one] using
    (hC t (by rw [abs_of_pos ht.1]; exact ht.2)).2 0

theorem Compose.radial_unit_word (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (Y t))
    (bnd : boundedWindows Y n) (meas : StronglyMeasurable (fun t => Y t 0)) :
    radialTests s {0} R ↔ unitRadial s R := by
  have lim' (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun j => cutAt s 1 (R t j)) atTop (𝓝 (Y t 0)) := by
    simpa only [Nat.cast_zero,zero_add] using lim t ht 0
  rw [radial_unit_iff lim]
  constructor
  · intro h
    obtain ⟨B,eq⟩ := width_word (unit_band_local bnd meas) meas.aestronglyMeasurable h
    refine ⟨0,B,?_⟩
    rw [eq]
    intro t ht u v
    have a := band_pair_limit zero_lt_one (lim' t ht) (s.P 1 u) (s.P 1 v)
    rw [subband_core s zero_lt_one le_rfl zero_lt_one,subband_core s zero_lt_one le_rfl zero_lt_one] at a
    unfold graphValue
    rw [pow_zero,Module.End.one_apply,Module.End.one_apply]
    exact a
  rintro ⟨d,B,h⟩
  obtain ⟨S,fin,C,δ,hδ,tail⟩ := wilson_width_map (word_width B) (restoreBand s d 1)
  refine ⟨S,fin,C,δ,hδ,?_⟩
  filter_upwards [tail,eventually_ge_atTop 0] with t ht ha
  rw [← (band_restored_iff zero_lt_one lim').mp h t ha]
  exact ht

#print axioms XuGap.Compose.integer_approx_of_word
#print axioms XuGap.Compose.radial_integer_word
#print axioms XuGap.Compose.unit_band_local
#print axioms XuGap.Compose.radial_unit_word
end XuGap
