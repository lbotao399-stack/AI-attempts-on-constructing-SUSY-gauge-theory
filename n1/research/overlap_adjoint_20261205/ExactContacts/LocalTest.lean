import ExactContacts.ReadMean

/-!
# Uniform small-value estimates for the interacting link law
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb
variable {L t C ε : ℝ} {K : ℕ}

def strength (d K J : ℕ) := (J:ℝ) * (price d J 1 ^ 4)^K

theorem strength_pos (d K : ℕ) (j : 0 < J) : 0 < strength d K J := by
  have a := zero_lt_one.trans_le (price_one d j le_rfl)
  unfold strength
  positivity

theorem exact_scale (d K J : ℕ) (g : 0 ≤ β) (B : ℝ) :
    intensity d K J (Real.sqrt (β+1)) (J/B) =
      strength d K J * (β+1)^(4*d*K) / B := by
  have u : price d J (Real.sqrt (β+1)) = price d J 1 * (β+1)^d := by
    unfold price
    rw [mul_one (3*(J:ℝ)),mul_pow (3*(J:ℝ)),pow_mul (Real.sqrt (β+1)),Real.sq_sqrt (by positivity),←mul_assoc]
  rw [intensity,strength,u,mul_pow,mul_pow,←pow_mul (β+1),←pow_mul (β+1),
      show d*4*K = 4*d*K by ring]
  ring

theorem local_test (d K : ℕ) (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Geometry, ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
      ∀ {F : Config b.n → ℂ} {s : Finset (Link b.n)}, s.card ≤ K →
      Continuous F → OnCurves d F → Supported s F → ∀ A, F A ≠ 0 →
      (∫ U, damp (C*(β+1)^(4*d*K)/‖F A‖) (F U) * weight false β U ∂linkMeasure b.n) ≤
        ε * mass false b.n β := by
  obtain ⟨B,q,y⟩ := envelope_ratio
  let L := chargeCost K B / ε
  have v : 0 < L := by unfold L chargeCost; positivity
  obtain ⟨J,j⟩ := exists_nat_gt (Real.exp L * L * (1 + K * (4 * (2*d:ℕ) : ℝ)))
  have h : 0 < J := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) j)
  letI : NeZero J := ⟨h.ne'⟩
  refine ⟨strength d K J,strength_pos _ _ h,?_⟩
  intro b β g z F s k c e r A a
  have u := norm_pos_iff.mpr a
  let R := Real.sqrt (β+1)
  have p₀ : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith)
  have v₀ : SampleBound s F L (intensity d K J R (J/‖F A‖)) R J := by
    intro U
    have w (i : Choices b.n J) : F (randomize R U U s i) = F (randomize R A U s i) := by
      exact r _ _ fun l t => by rw [randomize_on U U _ _ _ t,randomize_on A U _ _ _ t]
    simp_rw [w]
    exact probe_avg e p₀ p₀ (by positivity) A U s k (div_mul_cancel₀ _ u.ne').ge
      (fun l _ => reaches_all p₀ _ _) v.le (show sufficient d K J L from j.le)
  have w := single_test b g c r k v₀ q (y b β g z)
  dsimp [R] at w
  rw [exact_scale d K J g] at w
  apply le_of_mul_le_mul_left _ v
  rw [←mul_assoc,show L*ε = chargeCost K B from div_mul_cancel₀ _ p.ne']
  exact w

end ExactContacts.Fluctuation
