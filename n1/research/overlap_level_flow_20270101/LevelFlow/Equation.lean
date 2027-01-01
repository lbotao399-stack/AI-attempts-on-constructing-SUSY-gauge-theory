import LevelFlow.Blocks

/-! The entire single-step matrix. The change of profile units is applied to the input column. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}
variable {ι : Type} [Fintype ι] {d : ℕ}

def action (Q : ∀ n, Module.End ℂ (V n)) (ι : Type) [Fintype ι] (d : ℕ) :
    Module.End ℂ (Rows V ι d) :=
  LinearMap.pi fun i => (Q (field i)).comp (LinearMap.proj i)

def coeff (z : ℂ) (i j : Index ι d) : V (field j) →ₗ[ℂ] V (field i) :=
  z ^ order (jet j) • edge T B i j

def step (z : ℂ) (ι : Type) [Fintype ι] (d : ℕ) : Module.End ℂ (Rows V ι d) :=
  LinearMap.pi fun i => ∑ j : Index ι d, (coeff T B z i j).comp (LinearMap.proj j)

theorem row (z : ℂ) (x : Rows V ι d) (i : Index ι d) :
    step T B z ι d x i = ∑ j, z ^ order (jet j) • edge T B i j (x j) := by
  change (∑ j : Index ι d, (coeff T B z i j).comp (LinearMap.proj j)) x = _
  rw [LinearMap.sum_apply]
  rfl

theorem six (z : ℂ) {i j : Index ι d} (e : i ≠ j) (k : lower i j) (v : V (field j)) :
    coeff T B z i j v =
      (z ^ order (jet j) * (multiFac (diag (jet i - jet j)) / positionFac (jet i - jet j))) •
      restBlock T B (field j) v (residual k e) := by
  rw [coeff,LinearMap.smul_apply,below T B e k,smul_smul]
  rfl

theorem turn (h : T.works B s) (g : T.symmetry B s) (a : d ≤ s) (z : ℂ)
    (x : Rows V ι d) :
    step T B z ι d (action T.spin ι d x) = action T.spin ι d (step T B z ι d x) := by
  funext i
  change _ = T.spin (field i) (step T B z ι d x i)
  rw [row,row,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,← spin_edge T B h g a]
  rfl

end LevelFlow

#print axioms LevelFlow.row
#print axioms LevelFlow.six
#print axioms LevelFlow.turn
