import XuGap.Sprint78GapInterval
import XuGap.Sprint78FineDelay

/-!
# Calibration with the same graph, shift and field samples
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

theorem half_root : 7071/10000 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 7072/10000 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have b := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem price_window {c r v m : ℝ} (he : 0 < ε)
    (ht : 0 ≤ t) (small : t ≤ 1/1024) (hr : 0 ≤ r) (cap : r ≤ 1/8)
    (hc : 7/10 ≤ c) (hc' : c ≤ 3/4) (lo : 1-r ≤ v) (hi : v ≤ 1+r)
    (hm : |m - c*ε*v| ≤ r*ε+6*t*ε*v) :
    let d := 6*t + 2*r + 18*t^2
    (c-d)*ε ≤ m/(1+18*t^2) ∧ m/(1-t^2) ≤ (c+d)*ε := by
  let d := 6*t + 2*r + 18*t^2
  have tl : 0 ≤ c - 6*t := by linarith
  have th : c + 6*t ≤ 1 := by linarith
  obtain ⟨a,b⟩ := abs_le.mp hm
  have rawLo : (c-6*t-2*r)*ε ≤ m := by
    linarith only [a, mul_le_mul_of_nonneg_left lo (mul_nonneg tl he.le),
      mul_le_mul_of_nonneg_right (show c-6*t ≤ 1 by linarith) (mul_nonneg hr he.le)]
  have rawHi : m ≤ (c+6*t+2*r)*ε := by
    linarith only [b,mul_le_mul_of_nonneg_left hi
      (mul_nonneg (show 0 ≤ c+6*t by linarith) he.le),
      mul_le_mul_of_nonneg_right th (mul_nonneg hr he.le)]
  have a1 : c-d ≤ 1 := by unfold d; nlinarith
  have a2 : c+d ≤ 18 := by unfold d; nlinarith
  have defect : 0 < 1-t^2 := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    unfold d at a1
    linarith only [rawLo, mul_le_mul_of_nonneg_right a1 (mul_nonneg (sq_nonneg t) he.le)]
  · rw [div_le_iff₀ defect]
    unfold d at a2
    linarith only [rawHi, mul_le_mul_of_nonneg_right a2 (mul_nonneg (sq_nonneg t) he.le)]

/-- For a fixed selection the grid error can be taken arbitrarily small.
The term in t remains at fixed shift. -/
theorem calibrated_tail (s : Selection) (B : ℝ) {r : ℝ} (hr : 0 < r) (cap : r ≤ 1/8) :
    let t := (1+s.D*s.C)*s.ε
    let e := 6*t + 2*r + 18*t^2
    ∃ N : ℕ, ∀ (m : ℕ) [NeZero m], N ≤ m → ∀ {k : ℕ}, ready s B m k →
      ∀ {V : Config m} (d : Band V B), V ∈ patch (reference s.ε m) ((m:ℝ)⁻¹^4) →
      bracket d.F ((Real.sqrt 2/2-e)*s.ε) ((Real.sqrt 2/2+e)*s.ε) := by
  obtain ⟨N,h⟩ := fine_readings s B hr
  refine ⟨N,?_⟩
  intro m _ late k g V d q
  obtain ⟨lo,hi,err⟩ := h m late d q
  obtain ⟨a,b⟩ := price_window s.shift.1 s.shift.2.2.1 s.shift.2.2.2.1 hr.le cap
    (by linarith only [half_root.1] : 7/10 ≤ Real.sqrt 2 / 2)
    (by linarith only [half_root.2]) lo hi (effective_error s g d q err)
  exact widen (effective_bracket s g d q) a b

/-- The two endpoints use the same Band, field norm, and frequency. -/
theorem original_grid_window (s : Selection) (B : ℝ) (j : ℕ) (hj : s.J ≤ ((3^j:ℕ):ℝ)) :
    ∃ L : ℕ, ∀ (i l : ℕ), L ≤ l →
      let m : ℕ := 32*3^i*3^l
      ∀ [NeZero m], ∀ {V : Config m} (d : Band V B),
        V ∈ patch (reference s.ε m) ((m:ℝ)⁻¹^4) →
        bracket d.F (701/1000*s.ε) (714/1000*s.ε) := by
  obtain ⟨N,cert⟩ := calibrated_tail s B (by norm_num : (0:ℝ) < 1/20000) (by norm_num)
  obtain ⟨P,sizes⟩ := original_sizes s B j hj
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt N (by decide : 1 < (3:ℕ))
  refine ⟨max P a, ?_⟩
  intro i l hl m _ V d q
  obtain ⟨u,v⟩ := max_le_iff.mp hl
  have p : 3^a ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) v
  have ge : N ≤ m := ha.le.trans (p.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have t := s.shift.2.2.1
  have bound := s.shift.2.2.2.1
  have sqt := pow_le_pow_left₀ t bound 2
  apply widen (cert m ge (sizes i l u) d q)
  · exact mul_le_mul_of_nonneg_right (by linarith only [half_root.1,sqt,bound]) s.shift.1.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [half_root.2,sqt,bound]) s.shift.1.le

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.half_root
#print axioms XuGap.Sprint78.price_window
#print axioms XuGap.Sprint78.calibrated_tail
#print axioms XuGap.Sprint78.original_grid_window
