import PatchGap.Frame

/-! Linearize both frame endpoints and the prescribed transport in their actual order. The conjugate factor contributes the minus sign. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

theorem coord_lie (c : Fin 3) (u : Fin 3 → ℝ) : coord c (HeldChart.lie u) = u c := by
  change coord c (∑ i, u i • colorBasis i) = _
  simp [map_sum,map_smul,coord_basis]

theorem link_line (v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => fundamental (HeldChart.link (t • v))) (HeldChart.lie v) 0 := by
  simp only [HeldChart.link_value,map_smul]
  exact exp_at _

theorem star_line {f : ℝ → Mat2} {d : Mat2} (h : HasDerivAt f d 0) :
    HasDerivAt (fun t => star (f t)) (star d) 0 :=
  adj.hasFDerivAt.comp_hasDerivAt _ h

theorem pair_line (u v : Fin 3 → ℝ) (A : Mat2) (c : Fin 3) :
    HasDerivAt (fun t : ℝ => coord c (wrap (HeldChart.link (t • u))
      (HeldChart.link (t • v)) (1+t • A))) (u c + coord c A - v c) 0 := by
  have b := (link_line u).fun_mul ((along A).const_add 1)
  have d := (coord c).hasFDerivAt.comp_hasDerivAt _ (b.fun_mul (star_line (link_line v)))
  simp only [Function.comp_def,zero_smul,HeldChart.link_zero,fund_one,add_zero,mul_one,
    one_mul,star_one,HeldChart.skew,map_add,map_neg] at d
  rw [sub_eq_add_neg,← coord_lie c u,← coord_lie c v]
  exact d

omit [Fintype S] in
theorem diff_pair (x y r : S) (v : Pairs S × Slice S) (c : Fin 3) :
    HasDerivAt (fun t : ℝ =>
      coord c (dressed (t • v.1) (HeldChart.link ∘ (t • v.2)) x y) -
      coord c (dressed (t • v.1) (HeldChart.link ∘ (t • v.2)) r y))
      (coord c (v.1 x y) - coord c (v.1 r y) + (v.2 x c - v.2 r c)) 0 := by
  have d := (pair_line (v.2 x) (v.2 y) (v.1 x y) c).fun_sub
    (pair_line (v.2 r) (v.2 y) (v.1 r y) c)
  rw [show v.2 x c + coord c (v.1 x y) - v.2 y c - (v.2 r c + coord c (v.1 r y) - v.2 y c) =
    coord c (v.1 x y) - coord c (v.1 r y) + (v.2 x c - v.2 r c) by ring] at d
  exact d

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.coord_lie
#print axioms XuGap.PatchGap.link_line
#print axioms XuGap.PatchGap.star_line
#print axioms XuGap.PatchGap.pair_line
#print axioms XuGap.PatchGap.diff_pair
