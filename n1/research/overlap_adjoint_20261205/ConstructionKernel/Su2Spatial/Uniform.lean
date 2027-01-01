import Su2Spatial.Physical

/-! Uniformity is derived for a fixed thermal period. In particular, the
boundedness in the definition of a cylinder need not be uniform a priori. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}

variable {r : ℕ → FixedRegulator}

theorem cylinder.uniform (hc : cylinder b c) (hb : boundedBorel c)
    (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j U, ‖c (r j) U‖ ≤ M := by
  obtain ⟨I,_,f,_,ha⟩ := cylinder_coordinates r ht hs b
  obtain ⟨a,_,⟨M,hM⟩,he⟩ := ha c hc hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  choose d hd using fun j => (hb (r j)).2
  refine ⟨|M| + ∑ j ∈ Finset.range N, |d j|,by positivity,?_⟩
  intro j U
  by_cases hj : N ≤ j
  · rw [hN j hj U]
    exact (hM _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  · have hl := Finset.single_le_sum (f:=fun i => |d i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge hj))
    exact (hd j U).trans ((le_abs_self _).trans
      (hl.trans (le_add_of_nonneg_left (abs_nonneg _))))

theorem localTest.uniform (h : localTest b P) (m : ℝ)
    (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, testNorm (r j) m (P (r j)) ≤ M := by
  induction h with
  | zero => exact ⟨0,le_rfl,fun _ => (test_zero _ _).le⟩
  | add h g u v =>
    obtain ⟨M,hM,h₁⟩ := u
    obtain ⟨N,hN,h₂⟩ := v
    exact ⟨M+N,add_nonneg hM hN,fun i =>
      (test_triangle (h.finite (r i) m) (g.finite (r i) m)).trans
        (add_le_add (h₁ i) (h₂ i))⟩
  | @word k c x hc hb _ =>
    obtain ⟨M,hM,hu⟩ := hc.uniform hb ht hs
    refine ⟨M*(Real.sqrt m⁻¹)^k,by positivity,?_⟩
    intro i
    have hword := Presentation.word (r:=r i) (μ:=m) (c (r i))
      (fun _ j => boxRow (r i).geometry.n (x j)) M (fun _ => 1)
      (hb _).1 measurable_const hM (fun _ => zero_le_one)
      (fun U _ => hu i U) (fun _ _ _ => (basis_length _ _).le)
    exact (presentation_bounds hword).trans_eq (by simp)

end Thermal.Su2Construction
end
