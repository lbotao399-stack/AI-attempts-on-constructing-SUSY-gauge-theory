import BoundaryWords.Microscopic

/-! An explicit finite nonnegative sum for one renormalized coefficient. Its bound is uniform over all links and all lattice sites. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}

def wordCap (a m : ℝ) (l : List Factor) : ℝ :=
  ((l.length.factorial:ℝ) * ((Real.sqrt m)⁻¹)^l.length) *
    (a ^ (-(wordWeight l:ℝ)/2) * letterProduct l)

def rawCap (a m : ℝ) (r : ℕ) (P : Raw) : ℝ :=
  ∑ l ∈ allowed r, ‖coeff l P‖ * wordCap a m l

theorem wordCap_nn (p : 0 < a) (m : ℝ) (l : List Factor) : 0 ≤ wordCap a m l := by
  have := letterProduct_nn l
  unfold wordCap
  positivity

theorem rawCap_nn (p : 0 < a) (m : ℝ) (r : ℕ) (P : Raw) : 0 ≤ rawCap a m r P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (wordCap_nn p _ _)

theorem bound_raw (h : 0 < a) (p : 0 < m) (b : m ≤ 1)
    (U : Config n) (x : Site n) (P : Raw) (e : P ∈ rawDim r) :
    weighted m (order (polyAt a U x P)) ≤ rawCap a m r P := by
  conv_lhs => rw [expand_raw P e,map_sum,map_sum]
  apply (weighted_sum _ _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [map_smul,map_smul,weighted_scale]
  exact mul_le_mul_of_nonneg_left (ordered_word_bound h p b _ _ l)
    (norm_nonneg (coeffL l P))

theorem bound_ren (R : Renormalization tr) (i N : ℕ) (h : V ∈ Label.dim r)
    (p : 0 < m) (b : m ≤ 1) (U : Config (tr.size i N)) (x : Site (tr.size i N))
    (γ : List (Fin 4)) :
    weighted m (order (polyAt (tr.a N) U x (R.ren i N V γ))) ≤
      rawCap (tr.a N) m r (R.ren i N V γ) :=
  bound_raw (tr.a_pos N) p b _ _ _
    (LatticeDag.OneMap.polyDim_mono (Nat.sub_le _ _) (R.ren_dim i N r V h γ)).1

#print axioms BoundaryWords.wordCap
#print axioms BoundaryWords.rawCap
#print axioms BoundaryWords.wordCap_nn
#print axioms BoundaryWords.rawCap_nn
#print axioms BoundaryWords.bound_raw
#print axioms BoundaryWords.bound_ren

end BoundaryWords
end
