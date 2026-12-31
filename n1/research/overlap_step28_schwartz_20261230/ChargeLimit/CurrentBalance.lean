import ChargeLimit.CurrentNear
import ChargeLimit.CurrentFar

/-! The sign and rate from the separated time component and a
single local trace. No spatially growing flux test is required. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}

structure Reading (n : ℕ) (χ ζ : Profile) (j : Current) (H : ℝ → ℝ)
    (B C D : ℝ) : Prop where
  order : 5 ≤ n
  window : Window χ B
  cutoff : Local ζ
  near : Growth j C
  far : Outer n j D
  positive : ∀ R, 1 ≤ R → Hankel (panel χ j R)
  local_read : ∀ t, 0 < t → H t = read ζ j t

namespace Reading
variable (p : Reading n χ ζ j H B C D)
include p

theorem balance : Balance n 3 (panel χ j) H (mass χ * D) (B*C * cost) := by
  refine ⟨by have := p.order; omega,p.positive,fun R hR =>
    panel_tail p.window (zero_lt_one.trans_le hR) (fun _ ht => p.near.tail ht),?_⟩
  intro R hR
  have hr := zero_lt_one.trans_le hR
  refine ⟨read (away ζ χ R) j,p.far.start _,fun h hh =>
    ⟨far_bound p.cutoff p.window p.far hr hh,fun u hu => ?_⟩⟩
  have ht := hh.1.trans_le hu.1
  rw [p.local_read u ht]
  exact near_bound p.cutoff p.window p.near hr hh hu.1 (p.far.cont u ht)

theorem sign (hc : ContinuousWithinAt H (Ici 0) 0) : 0 ≤ H 0 := p.balance.sign hc

theorem rate (hj : ∀ h ∈ Ioc (0:ℝ) 1, |Δ n h H 0| ≤ J*h^n)
    (hR : 1 ≤ R) (ht : 1 ≤ t) :
    0 ≤ panel χ j R t ∧ panel χ j R t ≤ H 0 +
      (J + (mass χ * D + (2^n-1)*(B*C * cost))) / R^(exponent n 3) :=
  p.balance.rate hj hR ht

end Reading
end ChargeLimit.VacuumSign
