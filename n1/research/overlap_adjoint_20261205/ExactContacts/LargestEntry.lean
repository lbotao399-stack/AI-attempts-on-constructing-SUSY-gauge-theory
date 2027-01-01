import ExactContacts.MagneticVacuum
import ExactContacts.MassNumerator

/-!
# Extracting one large mixed determinant without changing the reference measure
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}
variable {w : Point n → Point n → ℝ}

theorem single_entry (b : Geometry) (β : ℝ) {w : Point b.n → Point b.n → ℝ}
    (p : ∀ x y, 0 ≤ w x y) (x y : Point b.n) (A : Config b.n) :
    w x y * massiveEntry β 0 x y A ≤ massiveColumn β 0 w A := by
  have d (u v : Point b.n) : 0 ≤ w u v * massiveEntry β 0 u v A :=
    mul_nonneg (p _ _) (massiveEntry_nonneg b β 0 _ _ _)
  exact (Finset.single_le_sum (f:=fun j => w x j * massiveEntry β 0 x j A)
    (fun _ _ => d _ _) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => d u v) (Finset.mem_univ x))

theorem pair_count (n : ℕ) [NeZero n] :
    (Fintype.card (Point n × Point n) : ℝ) ≤ 36^(n^4) := by
  rw [Fintype.card_prod,Nat.cast_mul,show (36:ℝ)=6*6 by norm_num,mul_pow]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (points_price n)

theorem largest_mixed (b : Geometry) {V : Config b.n} {w : Point b.n → Point b.n → ℝ}
    (h : 0 < twistedGauge β V) (e : ∀ x y, 0 ≤ w x y)
    (u : 0 < a) (v : twistedGauge β V * a^(b.n^4) ≤ massiveColumn β 0 w V) :
    ∃ x y, x ≠ y ∧ (a/36)^(b.n^4) ≤
      w x y * magnitude (switched (Magnetic.overlap V) (rowSet (doubleRows x y))) := by
  let F (j : Point b.n × Point b.n) := w j.1 j.2 * massiveEntry β 0 j.1 j.2 V
  obtain ⟨⟨x,y⟩,_,k⟩ := Finset.univ.exists_max_image F Finset.univ_nonempty
  have z : massiveColumn β 0 w V ≤ (36:ℝ)^(b.n^4) * F (x,y) := by
    have t : (∑ i, F i) ≤ ∑ _ : Point b.n × Point b.n, F (x,y) :=
      Finset.sum_le_sum k
    rw [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (pair_count b.n)
      (mul_nonneg (e x y) (massiveEntry_nonneg b _ _ x y _)))
  have r := v.trans z
  have p : 0 < F (x,y) := pos_of_mul_pos_right ((mul_pos h (pow_pos u _)).trans_le r)
    (by positivity)
  have d : x ≠ y := by
    intro a
    simp [F,massiveEntry,a] at p
  refine ⟨x,y,d,?_⟩
  simp only [F,massiveEntry,if_neg d,deformed_zero] at r
  rw [div_pow,div_le_iff₀' (by positivity)]
  apply le_of_mul_le_mul_left _ h
  exact r.trans_eq (by ring)

end ExactContacts.Radial
