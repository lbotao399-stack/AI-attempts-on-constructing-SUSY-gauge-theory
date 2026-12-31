import ChargeLimit.CrossVector

/-! The subtraction has no new Grassmann slot. Its six units carry
the old derivative bound, enlarged to that of a two-slot insertion. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

lemma Jet.basis (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (p : Component N) : Jet t⁻¹ (d+t) (X*gluino p) (b*t⁻¹) := by
  simpa only [Minor.field_single,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
    h.vector hb hd (inv_pos.mpr ht).le (mul_inv_cancel₀ ht.ne') (EuclideanSpace.single p 1)

lemma Jet.pair (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (p q : Component N) : Jet t⁻¹ (d+2*t) (X*(gluino p*gluino q)) (b*(t⁻¹)^2) := by
  rw [← mul_assoc,sq,← mul_assoc,show d+2*t = d+t+t by ring]
  exact (h.basis hb hd ht p).basis (by positivity) (by positivity) ht q

theorem Jet.quadratic (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (x : Lattice N) (u : Bool) :
    Jet t⁻¹ (d+2*t) (X*plainBilinear x u) (6 * (b*(t⁻¹)^2)) := by
  rw [← Minor.bilinear_norm u]
  change Jet _ _ (X * ∑ α, ∑ β, ∑ a, Minor.bilinearMatrix u α β •
    (gluino (x,α,a)*gluino (x,β,a))) _
  simp only [Finset.mul_sum,mul_smul_comm,Finset.sum_mul,mul_one]
  exact Jet.sum fun α => Jet.sum fun β => Jet.sum fun a =>
    (h.pair hb hd ht (x,α,a) (x,β,a)).scale (Minor.bilinearMatrix u α β)

lemma Jet.six (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t) :
    Jet t⁻¹ (d+2*t) (X * (6 • (1 : Grassmann N))) (6*b) := by
  have hh := (h.mono hb hd (show d ≤ d+2*t by linarith) le_rfl).scale 6
  rw [show (6:ℂ) = ((6:ℕ):ℂ) from by norm_num,Nat.cast_smul_eq_nsmul] at hh
  rw [mul_smul_comm,mul_one]
  simpa using hh

theorem Jet.bilinear (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (x : Lattice N) (U : GaugeField (N*2)) (u : Bool) :
    Jet t⁻¹ (d+2*t) (X * latticeField x U (.bilinear u)) (b*price t⁻¹ (.bilinear u)) := by
  change Jet _ _ (X * (plainBilinear x u - 6 • 1)) _
  rw [mul_sub,price,show b*(6*(t⁻¹)^2+6) = 6*(b*(t⁻¹)^2) + 6*b by ring]
  exact (h.quadratic hb hd ht x u).sub (h.six hb hd ht)

end ChargeLimit.Cross
