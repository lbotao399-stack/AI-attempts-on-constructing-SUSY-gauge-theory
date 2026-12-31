import ChargeLimit.FlatAverage

/-! Interchange of the two odd words gives a minus sign. The
sum of their two norm kernels therefore admits a time difference
which vanishes at zero wherever it is smooth. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

def reverseOrder (G : Current) (t : ℝ) (z : Space) := -G (-t) (-z)

def bothOrders (G : Current) (t : ℝ) (z : Space) := G t z - G (-t) z

structure TwoSided (G : Current) (K m : ℕ) (ρ C D : ℝ) : Prop where
  size : 0 ≤ C
  cost : 0 ≤ D
  forward : PositiveContinuous G
  backward : PositiveContinuous (fun t => G (-t))
  power : ∀ t : ℝ, t ≠ 0 → ∀ z, |G t z| ≤ C / (min 1 |t|)^K
  smooth : ∀ z, ρ ≤ ‖z‖ → ContDiff ℝ m (fun r => G r z)
  bound : ∀ z, ρ ≤ ‖z‖ → ∀ u ∈ Icc (-(m:ℝ)) m,
    |iteratedDeriv m (fun r => G r z) u| ≤ D

lemma orders_jet (hd : ContDiff ℝ m f)
    (hb : ∀ u ∈ Icc (-(m:ℝ)) m, |iteratedDeriv m f u| ≤ D) :
    Jet m (fun r => f r - f (-r)) (Icc 0 m) (2*D) := by
  have hu : ContDiff ℝ m (fun r => f r - f (-r)) := hd.sub (hd.comp contDiff_neg)
  constructor
  · intro k hk u _
    exact hu.differentiable_iteratedDeriv k (by exact_mod_cast hk) u
  · intro u hx
    have he := (odd_jet hd hb).bound u hx
    rw [iteratedDeriv_div_const,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    linarith only [he]

namespace TwoSided
variable (d : TwoSided G K m ρ C D)
include d

lemma point_power (hh : h ∈ Ioc (0:ℝ) 1) (ht : h ≤ |t|) (z : Space) :
    |G t z| ≤ C * h⁻¹^K := by
  have hp := hh.1.trans_le ht
  rw [inv_pow,← div_eq_mul_inv]
  exact (d.power t (abs_pos.mp hp) z).trans (div_le_div_of_nonneg_left d.size
    (pow_pos hh.1 _) (pow_le_pow_left₀ hh.1.le (le_min hh.2 ht) _))

theorem kernel : WordKernel (bothOrders G) K m ρ (2*C) (2*D) where
  near_cost := mul_nonneg (by norm_num) d.size
  far_cost := mul_nonneg (by norm_num) d.cost
  start _ := by simp [bothOrders]
  cont := ContinuousOn.sub d.forward d.backward
  power h hh t ht z := by
    have hu := ht.trans (le_abs_self t)
    have hv : h ≤ |-t| := by rwa [abs_neg]
    unfold bothOrders
    exact (abs_sub _ _).trans ((add_le_add (d.point_power hh hu z)
      (d.point_power hh hv z)).trans_eq (by ring))
  far z hz := orders_jet (d.smooth z hz) (d.bound z hz)

end TwoSided
end ChargeLimit.Flat
