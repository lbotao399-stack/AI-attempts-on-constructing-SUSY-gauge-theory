import LevelFlow.Inversion

/-! Both parts of the input scaling are diagonal. They are stripped from the right of the step. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}
variable {ι : Type} [Fintype ι] {d : ℕ}

def units (b : ℕ → ℂ) (r : ℂ) (ι : Type) [Fintype ι] (d : ℕ) :
    Module.End ℂ (Rows V ι d) :=
  LinearMap.pi fun i => (b (field i) * r ^ order (jet i)) • LinearMap.proj i

theorem units_at (b : ℕ → ℂ) (r : ℂ) (x : Rows V ι d) (i : Index ι d) :
    units b r ι d x i = (b (field i) * r ^ order (jet i)) • x i := rfl

def stripped (b : ℕ → ℂ) (ι : Type) [Fintype ι] (d : ℕ) : Module.End ℂ (Rows V ι d) :=
  (step T B 1 ι d).comp (units b 1 ι d)

theorem stripped_row (b : ℕ → ℂ) (x : Rows V ι d) (i : Index ι d) :
    stripped T B b ι d x i = ∑ j, b (field j) • edge T B i j (x j) := by
  rw [stripped,LinearMap.comp_apply,row]
  simp only [units_at,one_pow,one_smul,mul_one,map_smul]

theorem restore (b : ℕ → ℂ) {z : ℂ} (u : z ≠ 0) (x : Rows V ι d) :
    step T B z ι d (units b z⁻¹ ι d x) = stripped T B b ι d x := by
  funext i
  rw [row,stripped_row]
  apply Finset.sum_congr rfl
  intro j _
  rw [units_at,map_smul,inv_pow,mul_comm (b _),mul_smul,smul_inv_smul₀ (pow_ne_zero _ u)]

theorem cancel (b : ℕ → ℂ) (h : ∀ n, 0 < n → n ≤ d → b n ≠ 0) {z : ℂ} (u : z ≠ 0)
    (x : Rows V ι d) :
    units b z⁻¹ ι d (units (fun n => (b n)⁻¹) z ι d x) = x := by
  funext i
  rw [units_at,units_at,inv_pow,smul_smul,mul_mul_mul_comm, mul_inv_cancel₀ (h _ (pos i) (small i)),
    inv_mul_cancel₀ (pow_ne_zero _ u),mul_one,one_smul]

end LevelFlow

#print axioms LevelFlow.units_at
#print axioms LevelFlow.stripped_row
#print axioms LevelFlow.restore
#print axioms LevelFlow.cancel
