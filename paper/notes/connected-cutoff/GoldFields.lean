import GoldMoving
import GoldMonth
set_option maxHeartbeats 800000

/-! Beam projection of the normalized compensated fields. The same norm
estimate as on an elected course suffices, even with distinct nonzero
scalar factors in the identification of the two laws. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

open YM.CF.Paige YM.CF.Dial
open scoped InnerProductSpace

variable {a : Side}

theorem beamProbability_scaled {z : Orbit a → ℂ} {V : Orbit a → Phys a}
    {c : ℂ} (hc : c ≠ 0) (he : ∀ᵐ s ∂city _, beamZ a (V s) = c * z s) :
    ∀ᵐ s ∂city _, beamProbability z s =
      beamZ a ((∫ u, beamZ a (V u) ∂city _)⁻¹ • V s) := by
  have hq := integral_congr_ae he
  rw [integral_const_mul] at hq
  filter_upwards [he] with s hs
  rw [hq,beamProbability,beamZ,inner_smul_right,← beamZ,hs,mul_comm,← div_eq_mul_inv,
    mul_div_mul_left _ _ hc]

theorem beamProbability_test_limit (z z' : ℕ → Orbit a → ℂ)
    (V V' : ℕ → Orbit a → Phys a)
    (hv : ∀ᶠ n in atTop, ∀ᵐ s ∂city _, beamProbability (z n) s = beamZ a (V n s))
    (hv' : ∀ᶠ n in atTop, ∀ᵐ s ∂city _, beamProbability (z' n) s = beamZ a (V' n s))
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ s ∂city _, ‖V n s - V' n s‖ ≤ ε) :
    ∀ t : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) * t (readLinks s) ∂city _)
        atTop (𝓝 0) := by
  intro t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (‖t‖+1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hη' : η * ‖t‖ < ε :=
    (mul_lt_mul_of_pos_left (lt_add_one ‖t‖) hη).trans_eq (div_mul_cancel₀ _ (by positivity))
  filter_upwards [hv,hv',h η hη] with n hn hn' hc
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hη'
  refine (norm_integral_le_of_norm_le_const (C:=η * ‖t‖) ?_).trans_eq ?_
  · filter_upwards [hn,hn',hc] with s hs hs' hd
    rw [hs,hs',norm_mul,beamZ,beamZ,← inner_sub_right]
    refine mul_le_mul ?_ (t.norm_coe_le_norm _) (norm_nonneg _) hη.le
    exact (norm_inner_le_norm ..).trans (by rw [(tickB a).2,one_mul]; exact hd)
  · rw [probReal_univ,mul_one]

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {A : Grace K R L} {δ : ℝ} {m B : Side}
    (U : Grasp A.U B δ) (S : Loom (mid m B))

theorem beamProbability_compensated {z : Orbit (mid m B) → ℂ}
    {Z : GramM (mid m B)} {c : ℂ} (hc : c ≠ 0)
    (he : ∀ᵐ s ∂city _, beamZ _ (denZ Z U S s) = c * z s) :
    ∀ᵐ s ∂city _, beamProbability z s =
      beamZ _ ((Complex.exp (-Z.v) * partitionZ Z U S)⁻¹ •
        (Complex.exp (-Z.v) • denZ Z U S s)) := by
  filter_upwards [beamProbability_scaled (V:=denZ Z U S) hc he] with s hs
  rw [hs,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
  rfl

theorem elected_field_tests
    (Z Z' : ℕ → GramM (mid m B)) (z z' : ℕ → Orbit (mid m B) → ℂ)
    (h : ∀ᶠ n in atTop, ∃ c ≠ (0 : ℂ), ∀ᵐ s ∂city _, beamZ _ (denZ (Z n) U S s) = c * z n s)
    (h' : ∀ᶠ n in atTop, ∃ c ≠ (0 : ℂ), ∀ᵐ s ∂city _, beamZ _ (denZ (Z' n) U S s) = c * z' n s)
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
      ‖(Complex.exp (-(Z n).v) * partitionZ (Z n) U S)⁻¹ •
        (Complex.exp (-(Z n).v) • denZ (Z n) U S s) -
       (Complex.exp (-(Z' n).v) * partitionZ (Z' n) U S)⁻¹ •
        (Complex.exp (-(Z' n).v) • denZ (Z' n) U S s)‖ ≤ ε) :
    ∀ t : C(GaugeField (mid m B*2),ℂ), Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) * t (readLinks s) ∂city _)
        atTop (𝓝 0) := by
  let v := fun (X : GramM (mid m B)) (s : Orbit (mid m B)) =>
    (Complex.exp (-X.v) * partitionZ X U S)⁻¹ • (Complex.exp (-X.v) • denZ X U S s)
  refine beamProbability_test_limit z z' (v ∘ Z) (v ∘ Z') ?_ ?_ ?_
  · filter_upwards [h] with n hn
    obtain ⟨c,hc,he⟩ := hn
    exact beamProbability_compensated U S hc he
  · filter_upwards [h'] with n hn
    obtain ⟨c,hc,he⟩ := hn
    exact beamProbability_compensated U S hc he
  · intro ε hε
    exact (hc ε hε).mono fun _ hn => ae_of_all _ hn

theorem joint_tests_past {D : ℝ}
    {z z' y y' : ℕ → Orbit a → ℂ} {e e' : ℕ → ℂ}
    {H H' F F' : ℕ → C(GaugeField (a*2),ℂ)}
    (h : ∀ᶠ n in atTop, JointReading D (z n) (y n) (e n) (H n) (F n))
    (h' : ∀ᶠ n in atTop, JointReading D (z' n) (y' n) (e' n) (H' n) (F' n))
    (hp : ∀ t : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) * t (readLinks s) ∂city _)
        atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) *
       star (beamProbability (z m) s - beamProbability (z' m) s) ∂city _) atTop (𝓝 0) := by
  filter_upwards [h,h'] with m hm hm'
  simp_rw [← hm.normalized,← hm'.normalized]
  exact hp (star (H m - H' m))

end
end Paper.Occupied
