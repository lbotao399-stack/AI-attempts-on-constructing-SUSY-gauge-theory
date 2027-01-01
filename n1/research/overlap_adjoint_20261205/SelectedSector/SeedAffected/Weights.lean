import SeedReserves.Actual

/-! Row and column sums are kept separate in (10.14). Only the column price can multiply the strong-input mass. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open SeedReserves
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : I → J → ℝ} {B : J → K → ℝ} {x : J → ℝ} {y : K → ℝ}
    {s t u v z : ℝ}

def read (A : I → J → ℝ) (x : J → ℝ) (i : I) := ∑ j, A i j*x j

def chain (A : I → J → ℝ) (B : J → K → ℝ) (i : I) (k : K) :=
  ∑ j, A i j*B j k

structure Bounds (A : I → J → ℝ) (s t : ℝ) : Prop where
  pos : 0 ≤ s
  nonneg : 0 ≤ t
  entry : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j ≤ s
  column : ∀ j, ∑ i, A i j ≤ t

omit [Fintype I] [Fintype K] in
theorem exists_path {i : I} {k : K} (h : chain A B i k ≠ 0) :
    ∃ j, A i j ≠ 0 ∧ B j k ≠ 0 := by
  by_contra! e
  apply h
  exact Finset.sum_eq_zero fun j _ => by
    by_cases a : A i j = 0
    · rw [a,zero_mul]
    rw [e j a,mul_zero]

omit [Fintype I] in
theorem read_chain (A : I → J → ℝ) (B : J → K → ℝ) (y : K → ℝ) (i : I) :
    read (chain A B) y i = read A (read B y) i := by
  simp only [read,chain,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem compose (h : Bounds A s t) (g : Bounds B u v) :
    Bounds (chain A B) (s*u) (t*v) := by
  refine ⟨mul_nonneg h.pos g.pos,mul_nonneg h.nonneg g.nonneg,
    fun i k => Finset.sum_nonneg (fun j _ => mul_nonneg (h.entry i j) (g.entry j k)),?_,?_⟩
  · intro i
    unfold chain
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact (rows (h.entry i) (fun j _ => g.row j)).trans
      (mul_le_mul_of_nonneg_right (h.row i) g.pos)
  intro k
  unfold chain
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [mul_comm t v]
  simp_rw [mul_comm _ (B _ k)]
  exact (rows (fun j => g.entry j k) (fun j _ => h.column j)).trans
    (mul_le_mul_of_nonneg_right (g.column k) h.nonneg)

theorem transport (h : Bounds A s t) (i : I)
    (hx : ∀ j, A i j ≠ 0 → x j ≤ read B y j) :
    read A x i ≤ read (chain A B) y i := by
  rw [read_chain]
  apply Finset.sum_le_sum
  intro j _
  by_cases a : A i j = 0
  · simp [a]
  exact mul_le_mul_of_nonneg_left (hx j a) (h.entry i j)

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.read
#print axioms XuGap.SeedAffected.chain
#print axioms XuGap.SeedAffected.Bounds
#print axioms XuGap.SeedAffected.exists_path
#print axioms XuGap.SeedAffected.read_chain
#print axioms XuGap.SeedAffected.compose
#print axioms XuGap.SeedAffected.transport
