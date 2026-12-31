import ChargedWave.Coercive

/-! A fixed error about the two positive free coefficients suffices. They may vary independently across the finite lattices. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

structure Near (x : Readings) (α δ ε : ℝ) : Prop where
  plus : ‖x.plus - ↑(2*α : ℝ)‖ ≤ ε
  minus : ‖x.minus - ↑(2*δ : ℝ)‖ ≤ ε
  skew : ‖x.skew‖ ≤ 2*ε

theorem re_and_norm {z : ℂ} {a ε K : ℝ} (r : 0 < ε)
    (h : 2*ε ≤ a) (k : a ≤ K) (p : ‖z - ↑(2*a:ℝ)‖ ≤ ε) :
    3*ε ≤ z.re ∧ ‖z‖ ≤ 2*K + ε := by
  have w : 0 ≤ 2*a := by linarith
  constructor
  · have u := Complex.re_le_norm (↑(2*a:ℝ) - z)
    rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at u
    linarith
  have u := norm_add_le (z - ↑(2*a:ℝ)) ↑(2*a:ℝ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w] at u
  linarith

theorem bounds_of_near {x : Readings} {α δ ε K : ℝ}
    (r : 0 < ε) (a : 2*ε ≤ α) (d : 2*ε ≤ δ) (u : α ≤ K) (v : δ ≤ K)
    (p : Near x α δ ε) : Bounds x (3*ε) (2*ε) (2*K + ε) := by
  have t := re_and_norm r a u p.plus
  have z := re_and_norm r d v p.minus
  have w := Complex.re_le_norm (-x.skew)
  rw [Complex.neg_re,norm_neg] at w
  exact ⟨by positivity, by positivity, by linarith, by linarith, t.1, z.1,
    by linarith only [w,p.skew], t.2, z.2, by linarith only [p.skew,a,u,r]⟩

end ChargedWave

#print axioms ChargedWave.re_and_norm
#print axioms ChargedWave.bounds_of_near
