import SeedAffected.Weights

/-! The active row set pays the bounded inputs once per row. Every large read must be assigned, and then receives at most one full column bound. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open SeedReserves
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : I → J → ℝ} {B : J → K → ℝ} {x : J → ℝ} {y : K → ℝ}
    {s t u v z : ℝ}

def Assigned (H : Finset I) (G : Finset J) (A : I → J → ℝ) (x : J → ℝ) (z : ℝ) : Prop :=
  ∀ i ∈ H, ∀ j, A i j ≠ 0 → z < x j → j ∈ G

theorem charge_rows (h : Bounds A s t) {H : Finset I} {G : Finset J}
    (hz : 0 ≤ z) (hx : ∀ j, 0 ≤ x j) (stay : Assigned H G A x z) :
    ∑ i ∈ H, read A x i ≤ H.card*s*z + t*mass G x z := by
  classical
  let D := above G x z
  have e (i) (hi : i ∈ H) :
      read A x i ≤ s*z + ∑ j ∈ D, A i j*x j := by
    calc
      _ ≤ ∑ j, (A i j*z + if j ∈ D then A i j*x j else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases a : A i j = 0
        · simp [a]
        by_cases b : z < x j
        · rw [if_pos (show j ∈ D from Finset.mem_filter.mpr ⟨stay i hi j a b,b⟩)]
          exact le_add_of_nonneg_left (mul_nonneg (h.entry i j) hz)
        refine (mul_le_mul_of_nonneg_left (le_of_not_gt b) (h.entry i j)).trans
          (le_add_of_nonneg_right ?_)
        split
        · exact mul_nonneg (h.entry i j) (hx j)
        exact le_rfl
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (h.row i) hz) _
  refine (Finset.sum_le_sum e).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← mul_assoc,
    Finset.sum_comm,mass,Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum ?_) _
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ H) (fun i _ _ => h.entry i j)).trans (h.column j)) (hx j)

theorem scale (h : Bounds A s t) (hz : 0 ≤ z) :
    Bounds (fun i j => z*A i j) (z*s) (z*t) := by
  refine ⟨mul_nonneg hz h.pos,mul_nonneg hz h.nonneg,
    fun i j => mul_nonneg hz (h.entry i j),?_,?_⟩
  · intro i
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row i) hz
  intro j
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.column j) hz

theorem combine {D : I → J → ℝ} (h : Bounds A s t) (g : Bounds D u v) :
    Bounds (fun i j => A i j + D i j) (s+u) (t+v) := by
  refine ⟨add_nonneg h.pos g.pos,add_nonneg h.nonneg g.nonneg,
    fun i j => add_nonneg (h.entry i j) (g.entry i j),?_,?_⟩
  · intro i
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.row i) (g.row i)
  intro j
  rw [Finset.sum_add_distrib]
  exact add_le_add (h.column j) (g.column j)

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.Assigned
#print axioms XuGap.SeedAffected.charge_rows
#print axioms XuGap.SeedAffected.scale
#print axioms XuGap.SeedAffected.combine
