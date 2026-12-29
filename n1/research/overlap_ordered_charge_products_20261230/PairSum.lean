import ChargeSigns

/-!
# Addition of two ordered limits in the energy graph norms
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}


theorem sum_limit {x y : I → T.U.smooth} {a b : T.U.smooth} (k : ℕ)
    (hx : Tendsto (fun i => (graph T).p k (x i - a)) f (nhds 0))
    (hy : Tendsto (fun i => (graph T).p k (y i - b)) f (nhds 0)) :
    Tendsto (fun i => (graph T).p k (x i + y i - (a + b))) f (nhds 0) := by
  have lim := hx.add hy
  rw [zero_add] at lim
  refine squeeze_zero (fun i => (graph T).nonneg k _) (fun i => ?_) lim
  rw [show x i + y i - (a+b) = (x i-a)+(y i-b) by abel]
  exact (graph T).add k _ _

#print axioms LocalCharge.sum_limit
end LocalCharge
