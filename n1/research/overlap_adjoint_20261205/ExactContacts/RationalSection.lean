import ExactContacts.CurveDegree

/-!
# Operations at a prescribed power of the quadratic denominator
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def Quadratic (D : ℝ → ℝ) := Degree 2 (fun t => (D t:ℂ))

def Section (D : ℝ → ℝ) (d : ℕ) (f : ℝ → ℂ) : Prop :=
  Degree (2*d) (fun t => (D t:ℂ)^d * f t)

namespace Section
variable {f g : ℝ → ℂ} {D : ℝ → ℝ}

theorem const (h : Quadratic D) (d : ℕ) (z : ℂ) : Section D d (fun _ => z) := by
  unfold Section
  simp_rw [mul_comm _ z]
  exact ((show Degree 2 _ from h).pow d).scale z

theorem add (a : Section D d f) (b : Section D d g) : Section D d fun t => f t + g t := by
  unfold Section
  simp_rw [mul_add]
  exact Degree.add a b

theorem scale (a : Section D d f) (z : ℂ) : Section D d fun t => z * f t := by
  unfold Section
  simp_rw [mul_left_comm _ z]
  exact Degree.scale a z

theorem neg (a : Section D d f) : Section D d fun t => -f t := by
  simpa only [neg_one_mul] using a.scale (-1)

theorem sub (a : Section D d f) (b : Section D d g) : Section D d fun t => f t - g t := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul (a : Section D d f) (b : Section D k g) : Section D (d+k) fun t => f t * g t := by
  unfold Section
  simp_rw [mul_add 2,pow_add,mul_mul_mul_comm _ _ (f _) (g _)]
  exact Degree.mul a b

theorem up (a : Section D d f) (h : Quadratic D) (u : d ≤ k) : Section D k f := by
  simpa only [Nat.add_sub_of_le u,mul_one] using a.mul (const h (k-d) 1)

theorem conjugate (a : Section D d f) : Section D d fun t => conj (f t) := by
  simpa only [map_mul,map_pow,Complex.conj_ofReal] using Degree.conjugate a

theorem re (a : Section D d f) : Section D d fun t => ((f t).re:ℂ) := by
  simp_rw [Complex.re_eq_add_conj,div_eq_inv_mul]
  exact (a.add a.conjugate).scale _

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, Section D d (f i)) :
    Section D d (fun t => ∑ i ∈ s, f i t) := by
  unfold Section
  simp_rw [Finset.mul_sum]
  exact Degree.sum s (fun i t => (D t:ℂ)^d * f i t) h

end Section

end ExactContacts.Fluctuation
