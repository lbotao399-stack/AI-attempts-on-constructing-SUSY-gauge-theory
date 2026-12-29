import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000

/-! The estimates are on complex barred readings after physical normalization. -/

def PairBound (A e : ℝ) (z w : ℂ) : Prop :=
  ‖z‖ ≤ A ∧ ‖w‖ ≤ A ∧ ‖z - w‖ ≤ e

theorem product_change {A e : ℝ} {z w u v : ℂ}
    (a : PairBound A e z w) (b : PairBound A e u v) :
    ‖z*u-w*v‖ ≤ 2*A*e := by
  have h : 0 ≤ A := (norm_nonneg _).trans a.1
  rw [show z*u-w*v = z*(u-v)+(z-w)*v by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  have p := mul_le_mul a.1 b.2.2 (norm_nonneg _) h
  have q := mul_le_mul a.2.2 b.2.1 (norm_nonneg _) ((norm_nonneg _).trans a.2.2)
  linarith

def minor (x y s t : ℂ) := x*t-y*s

theorem minor_change {A e : ℝ} {x y s t u v p q : ℂ}
    (a : PairBound A e x u) (b : PairBound A e y v)
    (c : PairBound A e s p) (d : PairBound A e t q) :
    ‖minor x y s t - minor u v p q‖ ≤ 4*A*e := by
  rw [show minor x y s t - minor u v p q = (x*t-u*q)-(y*s-v*p) by unfold minor;ring]
  exact (norm_sub_le _ _).trans (by linarith [product_change a d, product_change b c])

theorem protected_division {D h : ℝ} {d δ P : ℂ}
    (d0 : 0 < D) (a : D ≤ ‖d‖)
    (b : ‖δ-d‖ ≤ h) (c : ‖P‖ ≤ h) (e : 4*h ≤ D) :
    3/4*D ≤ ‖δ‖ ∧ δ ≠ 0 ∧ ‖P/δ‖ ≤ 2*h/D ∧ ‖P/δ‖ ≤ 1/2 := by
  have g := norm_sub_norm_le d δ
  rw [norm_sub_rev] at g
  have k : 3/4*D ≤ ‖δ‖ := by linarith
  have r : 0 < ‖δ‖ := by linarith
  have hp := (norm_nonneg P).trans c
  refine ⟨k, norm_pos_iff.mp r, ?_, ?_⟩
  · rw [norm_div, div_le_div_iff₀ r d0]
    calc
      _ ≤ h*D := mul_le_mul_of_nonneg_right c d0.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show D ≤ 2*‖δ‖ by linarith) hp]
  · rw [norm_div, div_le_iff₀ r]
    linarith

theorem ward_bound {A D ε : ℝ} {c₁ c₂ s₁ s₂ t₁ t₂ c s t : ℂ}
    (p : PairBound A ε c₁ 0) (q : PairBound A ε c₂ c)
    (r : PairBound A ε s₁ s) (u : PairBound A ε s₂ 0)
    (v : PairBound A ε t₁ t) (w : PairBound A ε t₂ 0)
    (a : 0 < D) (h : D ≤ ‖c‖*‖t‖) (b : 16*A*ε ≤ D) :
    let δ := minor c₁ c₂ t₁ t₂
    let P := minor s₂ s₁ t₂ t₁
    3/4*D ≤ ‖δ‖ ∧ δ ≠ 0 ∧ ‖P/δ‖ ≤ 2*(4*A*ε)/D ∧ ‖P/δ‖ ≤ 1/2 := by
  have g := minor_change u r w v
  have z : minor 0 s 0 t = 0 := by simp [minor]
  rw [z, sub_zero] at g
  exact protected_division a (by simpa [minor, norm_mul] using h) (minor_change p q v w) g
    (by linarith)

theorem disk_size {r D A u : ℝ} (r0 : 0 < r) (ha : 1 ≤ A) (h : D ≤ 1)
    (q : u ≤ r*D/(32*A^2)) :
    u ≤ r/2 ∧ 16*A*(2*A*u/r) ≤ D := by
  have a : 1 ≤ A^2 := by nlinarith
  rw [le_div_iff₀ (by positivity : 0 < 32*A^2)] at q
  constructor
  · by_contra! b
    nlinarith [mul_le_mul_of_nonneg_left h r0.le,
      mul_le_mul_of_nonneg_left a (show 0 ≤ u by linarith)]
  · rw [← mul_div_assoc, div_le_iff₀ r0]
    linarith

#print axioms Overlap.CommonSea.PairBound
#print axioms Overlap.CommonSea.product_change
#print axioms Overlap.CommonSea.minor
#print axioms Overlap.CommonSea.minor_change
#print axioms Overlap.CommonSea.protected_division
#print axioms Overlap.CommonSea.ward_bound
#print axioms Overlap.CommonSea.disk_size

end Overlap.CommonSea
