import ExactContacts.ActionWindow

/-!
# Volume-exponential removal of both tails on all sufficiently large lattices
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {q L : ℝ}

theorem window_separated (n : ℕ) [NeZero n] (l : 1 ≤ L) :
    1/(2*L^2)*(n:ℝ)^4 < 2*L*(n:ℝ)^4 := by
  have hn : 0 < n := NeZero.pos n
  apply mul_lt_mul_of_pos_right _ (by positivity)
  apply lt_of_le_of_lt ((div_le_one (by positivity)).mpr (show 1 ≤ 2*L^2 by nlinarith))
  linarith

theorem shell (p : 0 < q) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ N, ∀ (n : ℕ) [NeZero n], N ≤ n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (n:ℝ)^2 → ∀ P : Bool,
    (∫ U in outside P n β L, bare P β U ∂linkMeasure n) ≤ scale n β * q^(n^4) := by
  obtain ⟨L,l,h,a⟩ := width (half_pos p)
  obtain ⟨N,u⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop L))
  refine ⟨L,l,N,?_⟩
  intro n _ j β w k P
  have v := (bare_int (n:=n) P β)
  have d : Disjoint {U : Config n | β*deficit P U ≤ 1/(2*L^2)*(n:ℝ)^4}
      {U : Config n | 2*L*(n:ℝ)^4 ≤ β*deficit P U} :=
    Set.disjoint_left.mpr (fun _ b c => (not_le.mpr (window_separated n l)) (le_trans c b))
  have s := zero_le_one.trans w
  rw [outside,setIntegral_union d (upper_meas _ _ _ _) v.integrableOn v.integrableOn]
  apply (add_le_add (low_tail (lower_meas _ _ _ _) w k l (u n j) (fun _ b => b))
    (high_tail (upper_meas _ _ _ _) s k (fun _ b => b))).trans
  have := upper_pos
  have := gaugeCost_pos (by norm_num : (1:ℝ) ≤ 4)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (two_halves p (pow_pos (NeZero.pos _) _) (by positivity) (by positivity) a h)
      (scale_pos n s).le

end ExactContacts.Curvature
