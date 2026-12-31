import ChargeLimit.FluxHalf
import ChargeLimit.CurrentBalance

/-! Positivity of the outward flux from weak tests at one spatial
cutoff. Reflection is still in the form of finite Hankel matrices. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}

lemma trace_jet {I : Set ℝ} (hp : Continuous P) (hj : Jet n P I J) (c : ℝ) :
    Jet (n+1) (trace c P) I J := by
  have he : deriv (trace c P) = P := funext fun t => (trace_deriv hp c t).deriv
  constructor
  · intro k hk t ht
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (trace_deriv hp c t).differentiableAt
    | succ k =>
      rw [iteratedDeriv_succ',he]
      exact hj.diff k (Nat.lt_of_succ_lt_succ hk) t ht
  · rw [iteratedDeriv_succ',he]
    exact hj.bound

lemma trace_remainder (hp : Continuous P) (hn : 0 < n)
    (hj : Jet (n-1) P (Icc 0 n) J) (c : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) :
    |Δ n h (trace c P) 0| ≤ J*h^n := by
  have he := trace_jet hp hj c
  rw [Nat.sub_add_cancel hn] at he
  refine (he.mono ?_).remainder hh.1.le
  rw [zero_add]
  exact Icc_subset_Icc_right (mul_le_of_le_one_right (by positivity) hh.2)

structure Tested (n : ℕ) (χ ζ : Profile) (j : Current) (P : ℝ → ℝ)
    (Φ B C D : ℝ) : Prop where
  order : 5 ≤ n
  window : Window χ B
  cutoff : Local ζ
  near : Growth j C
  far : Outer n j D
  positive : ∀ R, 1 ≤ R → Hankel (panel χ j R)
  flux : Shells (read ζ j) P Φ

namespace Tested
variable (p : Tested n χ ζ j P Φ B C D)
include p

theorem reading : Reading n χ ζ j (trace (Φ/2) P) B C D :=
  ⟨p.order,p.window,p.cutoff,p.near,p.far,p.positive,fun _ ht => p.flux.readout ht⟩

theorem outward : 0 ≤ Φ := by
  have he := p.reading.sign (trace_cont p.flux.side _).continuousWithinAt
  rw [trace_zero] at he
  linarith only [he]

theorem energy (ha : 0 < a) (he : Φ = 2*a*e) : 0 ≤ e := by
  have hm := p.outward
  rw [he] at hm
  exact nonneg_of_mul_nonneg_right hm (by positivity)

theorem rate (hj : Jet (n-1) P (Icc 0 n) J) (hR : 1 ≤ R) (ht : 1 ≤ t) :
    0 ≤ panel χ j R t ∧ panel χ j R t ≤ Φ/2 +
      (J + (mass χ * D + (2^n-1)*(B*C * cost))) / R^(exponent n 3) := by
  have hn := p.reading.balance.order_pos
  simpa only [trace_zero] using p.reading.rate
    (fun _ hh => trace_remainder p.flux.side hn hj _ hh) hR ht

end Tested
end ChargeLimit.VacuumSign
