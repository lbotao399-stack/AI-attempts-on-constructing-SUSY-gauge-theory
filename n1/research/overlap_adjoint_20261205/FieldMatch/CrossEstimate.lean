import OrderedDescent

/-!
# The two unequal field orders before taking the intermediate limit

A single spectral tail controls each order separately, uniformly in
the spatial variables and above any positive time separation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

theorem nested_field (v : V) (h : d ≤ e) :
    J.cut d * C.full v e * J.cut d = C.full v d := by
  rw [C.split,C.split v d,mul_add,add_mul]
  exact congrArg₂ (· + ·)
    (physicalPoint_nested (Z₀.fields.form (C.label false v)) h 0)
    (physicalPoint_nested (Z₀.fields.form (C.label true v)) h 0)

theorem polynomial_field (v : V) :
    ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ e, 0 ≤ e → ‖C.full v e‖ ≤ c * (1+e)^k := by
  let A := Z₀.fields.form (C.label false v)
  let B := Z₀.fields.form (C.label true v)
  refine ⟨_,max (fieldDegree A) (fieldDegree B),
    add_nonneg (fieldConstant_nonneg A) (fieldConstant_nonneg B),?_⟩
  intro e he
  rw [C.split,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((physicalPoint_bound A he 0).trans ?_)
    ((physicalPoint_bound B he 0).trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+e) (le_max_left _ _)) (fieldConstant_nonneg A)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+e) (le_max_right _ _)) (fieldConstant_nonneg B)

def cross_middle (C : MultipletChart Z₀ F) (v w : V) (x : FourMomentum) (d e : ℝ) :=
  J.cut d * C.full v e * J.read (euclidean_wave x) * C.full w e * J.cut d

theorem cross_difference (v w : V) (x : FourMomentum) {f : ℝ} (hd : d ≤ e) (he : e ≤ f) :
    cross_middle C v w x d f - cross_middle C v w x d e =
      J.cut d * C.full v f * (J.read (euclidean_wave x) -
        J.cut e * J.read (euclidean_wave x) * J.cut e) * C.full w f * J.cut d := by
  unfold cross_middle
  rw [← nested_field C v he,← nested_field C w he,mul_sub,sub_mul,sub_mul]
  have g : J.cut d * (J.cut e * C.full v f * J.cut e) = J.cut d * C.full v f * J.cut e := by
    rw [← mul_assoc,← mul_assoc,J.nested hd]
  have k : J.cut e * C.full w f * J.cut e * J.cut d = J.cut e * C.full w f * J.cut d := by
    rw [mul_assoc,cut_right J hd]
  rw [g,mul_assoc _ (J.cut e * C.full w f * J.cut e) (J.cut d),k]
  simp only [mul_assoc]

theorem cross_bound (v w : V) (x : FourMomentum) {f : ℝ} (hd : d ≤ e) (he : e ≤ f) :
    ‖cross_middle C v w x d f - cross_middle C v w x d e‖ ≤
      ‖C.full v f‖ * ‖C.full w f‖ * Real.exp (-|x.1| * e) := by
  rw [cross_difference C v w x hd he]
  have h1 := (J.cut_band d).contraction
  have h2 := euclidean_tail J x e
  have aux (B D : H →L[ℂ] H) {u v : ℝ} (hb : ‖B‖ ≤ u) (hc : ‖D‖ ≤ v) :
      ‖B*D‖ ≤ u*v :=
    (norm_mul_le B D).trans (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb))
  exact (aux _ _ (aux _ _ (aux _ _ (aux _ _ h1 le_rfl) h2) le_rfl) h1).trans_eq (by ring)

theorem cross_summable (v w : V) (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℕ → ℝ, Summable g ∧
      ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, n ≤ e → e ≤ n+1 → ∀ x : FourMomentum, δ ≤ |x.1| →
        dist (cross_middle C v w x d n) (cross_middle C v w x d e) ≤ g n := by
  obtain ⟨A,k,ha,ca⟩ := polynomial_field C v
  obtain ⟨B,l,hb,cb⟩ := polynomial_field C w
  refine ⟨_,(Real.summable_pow_mul_exp_neg_nat_mul (k+l) hδ).mul_left
    (A * B * (3:ℝ)^(k+l)),?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop d),eventually_ge_atTop (1:ℕ)] with n hn h1
  intro e he hu x hx
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have he' : 0 ≤ e := by linarith
  have a := (ca e he').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 3*n) k) ha)
  have b := (cb e he').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 3*n) l) hb)
  rw [dist_comm,dist_eq_norm]
  refine (cross_bound C v w x hn he).trans ?_
  have c := mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)
  refine (mul_le_mul c (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hx) (Nat.cast_nonneg n))) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [pow_add,pow_add,mul_pow,mul_pow]
  ring

#print axioms XuGap.EnergyUnits.nested_field
#print axioms XuGap.EnergyUnits.polynomial_field
#print axioms XuGap.EnergyUnits.cross_difference
#print axioms XuGap.EnergyUnits.cross_bound
#print axioms XuGap.EnergyUnits.cross_summable
end EnergyUnits
end XuGap
