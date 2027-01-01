import AffineLinks.Vertical
import AffineLinks.Transverse
import AffineLinks.Carry

/-! Uniform reserves for a pass through all four directions. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable {b : ℝ}

theorem reserve (hb : b ∈ Icc (0:ℝ) 1) {x : ℝ} (p : 0 ≤ x) (q : x ≤ b/96) :
    x+x^2 ≤ b/95 := by
  have h := hb.1
  have k := hb.2
  nlinarith

theorem edges (u v : SU2) {t : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (q : gap u v ≤ b/96) :
    gap (point u v t) u ≤ t*(b/95) ∧
    gap (point u v t) v ≤ (1-t)*(b/95) := by
  have d : gap u v ≤ 1 := by linarith [hb.2]
  have f := reserve hb (gap_nonneg u v) q
  exact ⟨(low u v t ht d).trans (mul_le_mul_of_nonneg_left f ht.1),
    (high u v t ht d).trans (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ht.2))⟩

theorem vertical (u v : SU2) {t s : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (a : s-t = 1/3) (q : gap u v ≤ b/96) :
    gap (point u v t) (point u v s) ≤ gap u v / 3 + b/4608 := by
  have d : gap u v ≤ 1 := by linarith [hb.2]
  apply (third u v t s ht hs a d).trans
  have h : gap u v ≤ 1/96 := by linarith [hb.2]
  nlinarith [gap_nonneg u v]

theorem transverse {a A c C d D e E : SU2} {t s : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (p : gap a A ≤ b/96) (q : gap c C ≤ b/96)
    (f : gap d D ≤ b/96) (g : gap e E ≤ b/96)
    (bottom : gap (a*c) (d*e) ≤ s) (top : gap (A*C) (D*E) ≤ s) :
    gap (point a A t * point c C t) (point d D t * point e E t) ≤ s+b/4608 := by
  have h : b/96 ≤ 1 := by linarith [hb.2]
  apply (square ht h p q f g bottom top).trans
  nlinarith [hb.1,hb.2]

end AffineLinks

#print axioms AffineLinks.reserve
#print axioms AffineLinks.edges
#print axioms AffineLinks.vertical
#print axioms AffineLinks.transverse
