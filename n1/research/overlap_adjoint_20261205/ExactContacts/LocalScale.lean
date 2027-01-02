import ExactContacts.PenaltyMean

/-!
# Uniformity at the natural fluctuation scale of a local witness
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
variable {D ε : ℝ}

def Nearby (s : Finset (Link n)) (R B H r : ℝ) (F : Config n → ℂ) (P : Config n → ℝ) : Prop :=
  ∀ V, P V < H → ∃ A, Neighbour s (B/R) A V ∧ r ≤ ‖F A‖

theorem near_mean (d K : ℕ) (v : 0 < D) (p : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ b : Geometry, ∀ β r : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 → 0 < r →
    ∀ {F : Config b.n → ℂ} {P : Config b.n → ℝ} {s : Finset (Link b.n)},
      s.card ≤ K → Continuous F → OnCurves d F → Supported s F →
      Continuous P → (∀ U, 0 ≤ P U) → (∀ U V, (∀ l ∈ s, U l = V l) → P U = P V) →
      (∫ U, P U * weight false β U ∂linkMeasure b.n) ≤ D * mass false b.n β →
      Nearby s (Real.sqrt (β+1)) B H r F P →
      (∫ U, damp (C/r) (F U) * weight false β U ∂linkMeasure b.n) ≤ ε * mass false b.n β := by
  obtain ⟨Y,q,z⟩ := envelope_ratio
  let L := chargeCost K Y / (ε/2)
  let α := (ε/2)/D
  have l : 0 < L := by unfold L chargeCost; positivity
  have u : 0 < α := by unfold α; positivity
  obtain ⟨J,j⟩ := exists_nat_gt (Real.exp L * L * (1 + K * (4 * (2*d:ℕ) : ℝ)))
  have h : 0 < J := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) j)
  letI : NeZero J := ⟨h.ne'⟩
  refine ⟨max 1 (J/α),le_max_left _ _,fun B b₀ => ?_⟩
  have b₁ : 1 ≤ B+4 := by linarith
  have y := zero_lt_one.trans_le (price_one d h b₁)
  refine ⟨intensity d K J (B+4) J,by unfold intensity; positivity,?_⟩
  intro b β r g k x F P s a c e f m w t i o
  let G := fun U => α * P U
  have g₀ : Continuous G := continuous_const.mul m
  have w₀ : ∀ U, 0 ≤ G U := fun U => mul_nonneg u.le (w U)
  have j₀ : ∀ U V, (∀ l ∈ s, U l = V l) → G U = G V :=
    fun U V eq => congrArg (α * ·) (t U V eq)
  have s₀ := nearby_test e f (Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1)) b₀
    (by positivity : 0 ≤ (J:ℝ)/r) a l.le (show sufficient d K J L from j.le) w₀
    (fun V r₀ => by
      obtain ⟨A,near,big⟩ := o V (lt_of_lt_of_le ((lt_div_iff₀' u).mpr r₀) (le_max_right _ _))
      refine ⟨A,near,?_⟩
      exact (div_mul_cancel₀ (J:ℝ) x.ne').ge.trans (mul_le_mul_of_nonneg_left big (by positivity)))
  let T := intensity d K J (B+4) (J/r)
  have i₀ := single_test b g (cost_continuous T c g₀) (cost_supported T f j₀) a s₀ q (z b β g k)
  have a₁ : (∫ U, damp 1 (cost F G T U) * weight false β U ∂linkMeasure b.n) ≤
      ε/2 * mass false b.n β := by
    apply le_of_mul_le_mul_left _ l
    rw [←mul_assoc,show L*(ε/2) = chargeCost K Y from div_mul_cancel₀ _ (by positivity)]
    exact i₀
  have a₂ : (∫ U, G U * weight false β U ∂linkMeasure b.n) ≤ ε/2 * mass false b.n β := by
    simp only [G,mul_assoc,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left i u.le).trans_eq
      (by rw [← mul_assoc,show α*D = ε/2 from div_mul_cancel₀ _ v.ne'])
  rw [show intensity d K J (B+4) J / r = T by unfold T intensity;ring]
  exact (pay_mean b β w₀ g₀ c (by unfold T intensity;positivity)).trans
    ((add_le_add a₁ a₂).trans_eq (by ring))

end ExactContacts.Fluctuation
