import ExactContacts.ChordAverage

/-!
# Transport a positive density with a volume-exponential loss
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
open Marked
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

attribute [local instance] linkProb

variable (V : Config n) {f : Config n → ℝ} (c : Continuous f) (p : ∀ U, 0 ≤ f U)
  (h : t ∈ Icc (1/4:ℝ) 1) (e : r ≤ 1/4)

theorem fine_radius {r d : ℝ} (a : 0 < r) (b : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ)⁻¹ ≤ r ∧ (k:ℝ)⁻¹ ≤ d := by
  obtain ⟨i,w⟩ := exists_nat_one_div_lt (lt_min a b)
  rw [one_div] at w
  exact ⟨i+1, Nat.succ_pos _, by simpa using (lt_min_iff.mp w).1.le,
    by simpa using (lt_min_iff.mp w).2.le⟩

include c p h e in
theorem haar_transfer (a : 0 < r) :
    (∫ U in patch 1 r, f (transport V t U) ∂linkMeasure n) ≤
    (distortion^4)^(n^4) * ∫ W in patch V (4*r), f W ∂linkMeasure n := by
  apply le_of_forall_pos_sub_le
  intro ε b
  obtain ⟨d,l,j⟩ := uniform_chord c b
  obtain ⟨k,w,q,g⟩ := fine_radius a l
  have m : 0 < (k:ℝ)⁻¹ := by positivity
  have y (S T : Config n) (u : T ∈ patch S (k:ℝ)⁻¹) : f S - ε ≤ f T :=
    j S T ((patch_mem _ _ _).mpr fun i => ((patch_mem _ _ _).mp u i).trans_le g)
  have z := (lower_average V c t r y).trans (upper_average V c p h e w q)
  rw [mul_pow,mul_comm (distortion^_),mul_assoc] at z
  have v := le_of_mul_le_mul_left z (pow_pos (link_positive m) _)
  rw [integral_sub
      (bounded_comp f c (transport V t) (transport_measurable V t)).integrableOn
      (integrable_const ε).integrableOn,setIntegral_const,smul_eq_mul,pow_mul] at v
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_left b.le measureReal_le_one) _) v

end ExactContacts.Radial
