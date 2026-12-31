import ChargeLimit.CurrentCut
import ChargeLimit.TimeIntegral

/-! Only a finite jet of the time component at spatial distances
at least one-half is needed, uniformly over spatial translations. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}

structure Outer (n : ℕ) (j : Current) (D : ℝ) : Prop where
  cost : 0 ≤ D
  zero : ∀ z, j 0 z = 0
  cont : ∀ t, 0 < t → Continuous (j t)
  jet : ∀ z, 1/2 ≤ ‖z‖ → Jet n (fun r => j r z) (Icc 0 n) D

lemma Outer.slice (d : Outer n j D) (ht : 0 ≤ t) : Continuous (j t) := by
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,show j 0 = (fun _ => 0) from funext d.zero]
    exact continuous_const
  exact d.cont t ht

lemma Outer.start (d : Outer n j D) (ζ : Profile) : read ζ j 0 = 0 := by
  simp [read,d.zero]

lemma far_point (a : Local ζ) (d : Outer n j D) (χ : Profile) (R : ℝ)
    (hh : h ∈ Ioc (0:ℝ) 1) (z : Space) :
    |Δ n h (fun r => away ζ χ R z * j r z) 0| ≤ |scale χ R z| * (D*h^n) := by
  have hd := d.cost
  have hp := hh.1
  rw [diff_factor (away ζ χ R z) n h (fun r => j r z)]
  unfold away
  rcases le_total ‖z‖ (1/2) with hz|hz
  · rw [a.one z hz,sub_self,zero_mul,zero_mul,abs_zero]
    positivity
  have ha : |1-ζ z| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (a.range z).2)]
    exact sub_le_self _ (a.range z).1
  have hi : Icc 0 (0+n*h) ⊆ Icc (0:ℝ) n := by
    rw [zero_add]
    exact Icc_subset_Icc_right (mul_le_of_le_one_right (by positivity) hh.2)
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) ha)
    (((d.jet z hz).mono hi).remainder hh.1.le) (abs_nonneg _) (abs_nonneg _)

theorem far_bound (a : Local ζ) (w : Window χ B) (d : Outer n j D)
    (hR : 0 < R) (hh : h ∈ Ioc (0:ℝ) 1) :
    |Δ n h (read (away ζ χ R) j) 0| ≤ (mass χ * D)*R^3*h^n := by
  have hx := w.scaled hR
  have hi := (hx.1.integrable_of_hasCompactSupport hx.2 (μ:=volume)).abs
  have he := integrated_bound (u:=fun r z => away ζ χ R z * j r z)
    (t:=0) (n:=n) hi hh.1.le
    (fun _ hr => test_integrable (away_test a w hR) (d.slice hr.1))
    (far_point a d χ R hh)
  refine he.trans_eq ?_
  change mass (scale χ R) * (D*h^n) = _
  rw [scale_mass χ hR]
  ring

end ChargeLimit.VacuumSign
