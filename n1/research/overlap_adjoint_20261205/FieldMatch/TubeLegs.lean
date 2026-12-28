import TubeEuclidean

/-! # Heat regularization of both orientations of a point field -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



variable (C : MultipletChart Z₀ F) {δ f : ℝ}

def tubeHeat (J : JointSpectrum H) (δ : ℝ) := J.read (euclidean_wave (δ,0))

def tubeLegs (C : MultipletChart Z₀ F) (v : V) (d δ e : ℝ) : Op H × Op H :=
  (J.cut d * C.full v e * tubeHeat J δ, tubeHeat J δ * C.full v e * J.cut d)

def tubeLegLimit (C : MultipletChart Z₀ F) (v : V) (d δ : ℝ) :=
  limUnder atTop (tubeLegs C v d δ)

omit [CompleteSpace H] in
theorem tube_heat_comm (J : JointSpectrum H) (δ e : ℝ) :
    tubeHeat J δ * J.cut e = J.cut e * tubeHeat J δ :=
  (J.cut_comm (euclidean_bounded _) _).eq

omit [CompleteSpace H] in
theorem tube_heat_tail (J : JointSpectrum H) (a : 0 < δ) (e : ℝ) :
    ‖tubeHeat J δ - J.cut e * tubeHeat J δ‖ ≤ Real.exp (-δ * e) := by
  have h := euclidean_tail J (δ,0) e
  change ‖tubeHeat J δ - J.cut e * tubeHeat J δ * J.cut e‖ ≤ Real.exp (-|δ| * e) at h
  rwa [mul_assoc,tube_heat_comm,← mul_assoc,J.nested le_rfl,abs_of_pos a] at h

theorem tube_leg_diff (v : V) (δ : ℝ) (hd : d ≤ e) (he : e ≤ f) :
    tubeLegs C v d δ f - tubeLegs C v d δ e =
      (J.cut d * C.full v f * (tubeHeat J δ - J.cut e * tubeHeat J δ),
        (tubeHeat J δ - J.cut e * tubeHeat J δ) * C.full v f * J.cut d) := by
  unfold tubeLegs
  rw [← nested_field C v he]
  apply Prod.ext
  · simp only [Prod.fst_sub,mul_sub,← mul_assoc,J.nested hd]
  simp only [Prod.snd_sub,sub_mul]
  rw [← tube_heat_comm]
  simp only [mul_assoc,cut_right J hd]

theorem tube_leg_bound (v : V) (a : 0 < δ) (hd : d ≤ e) (he : e ≤ f) :
    dist (tubeLegs C v d δ e) (tubeLegs C v d δ f) ≤
      ‖C.full v f‖ * Real.exp (-δ * e) := by
  rw [dist_comm,dist_eq_norm,tube_leg_diff C v δ hd he,Prod.norm_def]
  have h := (J.cut_band d).contraction
  have g := tube_heat_tail J a e
  have aux (B D : Op H) {u v : ℝ} (hb : ‖B‖ ≤ u) (hc : ‖D‖ ≤ v) : ‖B*D‖ ≤ u*v :=
    (norm_mul_le B D).trans (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb))
  exact max_le ((aux _ _ (aux _ _ h le_rfl) g).trans_eq (by ring))
    ((aux _ _ (aux _ _ g le_rfl) h).trans_eq (by ring))

theorem tube_leg_limit (v : V) (d : ℝ) (a : 0 < δ) :
    Tendsto (tubeLegs C v d δ) atTop (𝓝 (tubeLegLimit C v d δ)) := by
  obtain ⟨A,k,ha,ca⟩ := polynomial_field C v
  have hg := (Real.summable_pow_mul_exp_neg_nat_mul k a).mul_left (A * (3:ℝ)^k)
  suffices ∃ X, Tendsto (tubeLegs C v d δ) atTop (𝓝 X) by
    obtain ⟨X,hX⟩ := this
    rwa [tubeLegLimit,hX.limUnder_eq]
  apply unit_limit _ hg
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop d),eventually_ge_atTop (1:ℕ)] with n hn h1
  intro e he hu
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have he' : 0 ≤ e := by linarith
  have b := (ca e he').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 3*n) k) ha)
  refine (tube_leg_bound C v a hn he).trans
    ((mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_pow]
  ring

#print axioms XuGap.EnergyUnits.tube_heat_comm
#print axioms XuGap.EnergyUnits.tube_heat_tail
#print axioms XuGap.EnergyUnits.tube_leg_diff
#print axioms XuGap.EnergyUnits.tube_leg_bound
#print axioms XuGap.EnergyUnits.tube_leg_limit

end EnergyUnits
end XuGap
