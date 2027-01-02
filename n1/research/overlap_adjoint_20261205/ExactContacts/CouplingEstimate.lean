import ExactContacts.PhysicalEnergy

/-!
# The energy slope before removing the cutoff
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open LatticeDag.Energy

theorem ratio_slope :
    ∃ C : ℝ, 0 < C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 →
      |logDeriv (ratio b.n) β| ≤ C*(b.n:ℝ)^4/β := by
  obtain ⟨c,C,h,u,N,t⟩ := physical_range
  refine ⟨C,u,N,?_⟩
  intro b j β p k
  rw [action_difference b (zero_le_one.trans p),le_div_iff₀ (by positivity),←abs_of_pos
    (by positivity : 0 < β),←abs_mul,abs_of_pos (by positivity : 0 < β),abs_le]
  obtain ⟨a,d⟩ := t b j _ p k false
  obtain ⟨y,f⟩ := t b j _ p k true
  have z : 0 ≤ c*(b.n:ℝ)^4 := by positivity
  constructor <;> linarith only [a,d,y,f,z]

theorem phase_bound {z : ℂ} {r x : ℝ} (p : 0 ≤ r) (k : r ≤ 1/2)
    (w : 0 ≤ x) (u : ‖z‖ ≤ r*x) :
    ‖Complex.exp z-1‖ ≤ 4*r*Real.exp x := by
  have g : x ≤ 2 * Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have e : Real.exp (x/2) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  rcases le_total ‖z‖ 1 with a|a
  · have j : x ≤ 2 * Real.exp x := by linarith
    apply (Complex.norm_exp_sub_one_le a).trans
    linarith [mul_le_mul_of_nonneg_left j p]
  have t := (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.mpr
    (u.trans (by nlinarith : r*x ≤ x/2)))
  have v : 1 ≤ 2*r*Real.exp (x/2) := by
    linarith [mul_le_mul_of_nonneg_left g p]
  have b := Real.one_le_exp (show 0 ≤ x/2 by linarith)
  have s := mul_le_mul_of_nonneg_right v (Real.exp_pos (x/2)).le
  rw [mul_assoc,←Real.exp_add,add_halves] at s
  apply (norm_sub_le ..).trans
  rw [norm_one]
  linarith

end ExactContacts.Curvature
