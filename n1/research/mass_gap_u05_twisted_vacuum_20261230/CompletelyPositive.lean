import TwistedVacuum.Sandwich

/-! Common left actions, sums, positive multiples and limits preserve the tests. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I Z : Type} [Fintype I]
variable {U V : Z → Z → Mat I}


theorem Squares.both (h : Squares U) (R : Z → Mat I) :
    Squares (fun x y => TwistedVacuum.both (R x) (R y) (U x y)) := by
  intro L i
  have t := h (fun x => L x * R x) i
  unfold reading at *
  simp only [combine]
  exact t

theorem Squares.add (h : Squares U) (g : Squares V) : Squares (fun x y => U x y + V x y) := by
  intro L i
  have t := (h L i).add (g L i)
  unfold reading at *
  simpa only [map_add,Matrix.add_apply,Complex.add_re] using t

theorem Squares.scale (h : Squares U) {r : ℝ} (hr : 0 ≤ r) :
    Squares (fun x y => r • U x y) := by
  intro L i
  have t := (h L i).scale hr
  unfold reading at *
  simpa only [map_smul,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using t

theorem squares_sum {J : Type} (s : Finset J) (Y : J → Z → Z → Mat I)
    (h : ∀ j, Squares (Y j)) : Squares (fun x y => ∑ j ∈ s, Y j x y) := by
  intro L i
  have t := tested_sum s (fun j => reading (Y j) L i) (fun j => h j L i)
  unfold reading at *
  simpa only [map_sum,Matrix.sum_apply,Complex.re_sum] using t

theorem squares_limit {Y : ℕ → Z → Z → Mat I} (h : ∀ n, Squares (Y n))
    (ht : ∀ x y, Tendsto (fun n => Y n x y) atTop (𝓝 (U x y))) : Squares U := by
  intro L i
  apply tested_limit (M := fun n => reading (Y n) L i) (fun n => h n L i)
  intro x y
  have hc : Continuous (fun X : Mat I => (both (L x) (L y) X i i).re) := by
    simp only [both_apply]
    fun_prop
  exact (hc.tendsto _).comp (ht x y)

#print axioms TwistedVacuum.Squares.both
#print axioms TwistedVacuum.Squares.add
#print axioms TwistedVacuum.Squares.scale
#print axioms TwistedVacuum.squares_sum
#print axioms TwistedVacuum.squares_limit

end TwistedVacuum
end
