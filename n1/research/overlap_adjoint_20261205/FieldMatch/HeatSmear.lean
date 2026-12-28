import HeatNormalize
import LocalBounds.PolynomialNet

/-!
# Short time smearing before selection and normalization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open ContinuousLinearMap

def heatMeasured (S : JointSpectrum H) (Ω : H)
    (Q : ℝ → Set (H →L[ℂ] H)) (C : ℝ) : Prop :=
  ∀ T r : ℝ, 0 < T → 0 < r → T*r ≤ 1 →
    ∀ B : H →L[ℂ] H, D3.EvenLocal (Q r) B → adjoint B = B → B * B = B → ‖B‖ ≤ 1 →
      ‖S.cut T * (B - ⟪Ω,B Ω⟫_ℂ • (1 : H →L[ℂ] H)) * S.cut T‖ ≤ C * (T*r)

def heatApprox (V : H →L[ℂ] H) (Ω : H) (Q : Set (H →L[ℂ] H))
    (A : H →L[ℂ] H) (z : H) : Prop :=
  ∀ x : H, ∀ a : ℝ, 0 < a → ∃ B : H →L[ℂ] H,
    D3.EvenLocal Q (B * adjoint B) ∧ ‖A x - B (V x)‖ ≤ a ∧ ‖adjoint B Ω - z‖ ≤ a

def heatShort (hg : S.cut 0 Ω = Ω) (Q : ℝ → Set (H →L[ℂ] H))
    (R : ℝ → ℝ → H →L[ℂ] H) (c : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ T, 1 ≤ T → ∀ r : ℝ, 0 < r → 2*r ≤ 1 →
    c * Real.exp (-t) * T ≤ r → ∀ f : TimeTest, ∀ hf : shortSupport r f,
    ∀ ht : 0 < T, let a := heatCuts hg ht
    heatApprox (S.cut T) Ω (Q (2*r/T)) (a.full (heatWord R t T) f)
      (a.full (fun j => star (heatWord R t T j)) hf.dagger Ω)

variable {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {t T c δ : ℝ} {b : ℕ}

theorem heat_move_coefficient {V : H →L[ℂ] H} (a : LiftCuts V Ω) (Y : ℕ → H →L[ℂ] H)
    (f : TimeTest) (z : ℂ) :
    a.full (fun j => z • Y j) f = a.full Y (z • f) := by
  unfold LiftCuts.full
  apply tsum_congr
  intro j
  apply integral_congr_ae
  filter_upwards with x
  simp only [LiftCuts.block,mul_smul_comm,smul_mul_assoc,SchwartzMap.smul_apply,
    smul_eq_mul,smul_smul,mul_comm (f x) z]

theorem heat_normalize_test {V : H →L[ℂ] H} (a : LiftCuts V Ω) (Y : ℕ → H →L[ℂ] H)
    {r : ℝ} (f : TimeTest) (hf : shortSupport r f) (z : ℂ) (hf' : shortSupport r (z • f)) :
    a.full (fun j => star (z • Y j)) hf.dagger =
      a.full (fun j => star (Y j)) hf'.dagger := by
  simp only [star_smul]
  rw [heat_move_coefficient]
  congr 1
  ext t
  change star z * conj (f t) = conj (z * f t)
  rw [map_mul]
  rfl

omit [CompleteSpace H] in
theorem heat_radius {u E : ℕ → ℝ} (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (h : ∀ i, heatSelection R δ b (u i) (E i)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, c * Real.exp (-(u i)) * E i ≤ r := by
  have h₀ := ((trace_exponential (by norm_num : (-3/4:ℝ) < 0)).comp hu).const_mul c
  rw [mul_zero] at h₀
  filter_upwards [h₀.eventually (gt_mem_nhds hr)] with i hi
  refine (mul_le_mul_of_nonneg_left (h i).2.2.1 (by positivity :
    0 ≤ c * Real.exp (-(u i)))).trans ?_
  rw [mul_assoc,← Real.exp_add,show -(u i)+u i/4 = (-3/4)*(u i) by ring]
  exact hi.le

theorem heat_short_scaled {u E : ℕ → ℝ} {hg : S.cut 0 Ω = Ω}
    (hs : heatShort hg Q R c) (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (h : ∀ i, heatSelection R δ b (u i) (E i))
    (hp : ∀ i, 0 < E i) {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ 1)
    (f : TimeTest) (hf : shortSupport r f) :
    ∀ᶠ i in atTop, let a := heatCuts hg (hp i)
      heatApprox (S.cut (E i)) Ω (Q (2*r/E i))
        (a.full (heatScaled R (u i) (E i)) f)
        (a.full (fun j => star (heatScaled R (u i) (E i) j)) hf.dagger Ω) := by
  filter_upwards [hu.eventually hs,heat_radius hc hu h hr] with i hi hi'
  let z : ℂ := ↑‖R (u i) (E i)‖⁻¹
  have k : shortSupport r (z • f) := by
    intro x hx
    simp [hf x hx]
  change heatApprox _ _ _ ((heatCuts hg (hp i)).full
    (fun j => z • heatWord R (u i) (E i) j) f)
    ((heatCuts hg (hp i)).full (fun j => star (z • heatWord R (u i) (E i) j)) hf.dagger Ω)
  rw [heat_move_coefficient,heat_normalize_test _ _ _ hf z k]
  exact hi (E i) (h i).2.1 r hr hr' hi' (z • f) k (hp i)

#print axioms XuGap.EnergyUnits.heat_move_coefficient
#print axioms XuGap.EnergyUnits.heat_normalize_test
#print axioms XuGap.EnergyUnits.heat_radius
#print axioms XuGap.EnergyUnits.heat_short_scaled

end EnergyUnits
end XuGap
