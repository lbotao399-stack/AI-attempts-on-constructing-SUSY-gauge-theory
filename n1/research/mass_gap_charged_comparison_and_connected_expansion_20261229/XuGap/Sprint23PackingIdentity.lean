import XuGap.Sprint23TwoInsertions

/-! Exact identification of the logarithmic insertion and its bilinear
part. The index set is the roster of regular components. Its supports
already include the query and exclusion data needed by the integrand. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable (X : I → Finset V) (a p q : I → R) (A : Finset I)

/-- Choose one occurrence in every actual packing. An incompatible
second choice is not replaced by an independent sample. -/
theorem insertion_sum (hx : ∀ i ∈ A, (X i).Nonempty) :
    insertion X a q A = ∑ i ∈ A, q i * gas X a (free X A (X i)) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with rfl | ⟨i,hi⟩
    · simp [insertion,gas,packs]
    have rec := ih (A.erase i) (erase_ssubset hi) (fun j hj => hx j (mem_of_mem_erase hj))
    let B := A.erase i
    have him : i ∉ B := by simp [B]
    have rec' := ih (free X B (X i))
      (Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hi))
      (fun j hj => hx j (mem_of_mem_erase (mem_filter.mp hj).1))
    have eq : A = insert i B := (insert_erase hi).symm
    have hself : ¬ Disjoint (X i) (X i) := by
      obtain ⟨x,hxi⟩ := hx i hi
      exact fun h => disjoint_left.mp h hxi hxi
    have hf : free X (insert i B) (X i) = free X B (X i) := by
      simp only [free,filter_insert, if_neg hself]
    change insertion X a q B = _ at rec
    rw [eq,insertion_insert _ _ _ him,rec,rec',sum_insert him,hf,← add_assoc,
      add_comm _ (q i * _)]
    congr 1
    change (∑ j ∈ B, q j * gas X a (free X B (X j))) +
      a i * (∑ j ∈ B with Disjoint (X j) (X i), q j * gas X a (free X (free X B (X i)) (X j))) = _
    rw [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hd : Disjoint (X i) (X j)
    · have hfree : free X (insert i B) (X j) = insert i (free X B (X j)) := by
        simp [free, filter_insert,hd]
      have hi' : i ∉ free X B (X j) := by simp [free,him]
      rw [if_pos hd.symm,hfree,gas_insert X a hi',free_union,free_union,union_comm (X i)]
      ring
    · have hfree : free X (insert i B) (X j) = free X B (X j) := by
        simp [free,filter_insert,hd]
      rw [if_neg (fun h => hd h.symm),hfree,mul_zero,add_zero]

/-- The exact derivative in a marked direction, multiplied by the
inverse regular gas. No analytic logarithm branch is needed. -/
theorem log_insertion (hx : ∀ i ∈ A, (X i).Nonempty) :
    insertion X a p A * inverse (gas X a A) = ∑ i ∈ A, p i * avoid X a A (X i) := by
  rw [insertion_sum X a p A hx, sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Direct double insertion followed by the connected subtraction.
The direct packing of D and E exists only when their supports are disjoint. -/
def pairKernel (D E : Finset V) : R :=
  (if Disjoint E D then avoid X a A (D ∪ E) else 0) - avoid X a A D * avoid X a A E

theorem covariance_pairs (D : Finset V) (hx : ∀ i ∈ A, (X i).Nonempty) :
    covariance X a q A D = ∑ i ∈ A, q i * pairKernel X a A D (X i) := by
  unfold covariance
  rw [insertion_sum X a q (free X A D) (fun i hi => hx i (mem_filter.mp hi).1), insertion_sum X a q A hx]
  change (∑ i ∈ A with Disjoint (X i) D, q i * gas X a (free X (free X A D) (X i))) *
    inverse (gas X a A) - _ = _
  rw [sum_filter, sum_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold pairKernel avoid
  rw [free_union]
  split <;> ring

theorem contact (D : Finset V) (hne : D.Nonempty) :
    pairKernel X a A D D = -(avoid X a A D)^2 := by
  obtain ⟨x,hx⟩ := hne
  unfold pairKernel
  rw [if_neg (fun h => disjoint_left.mp h hx hx),zero_sub,pow_two]

/-- Return a mixed increment b on a *single* component, plus the connected
term formed from two components. This separates linear transport of a
preexisting mixed increment from birth in the regular gas. -/
theorem split_mixed (b : I → R) (hx : ∀ i ∈ A, (X i).Nonempty) :
    insertion X a b A * inverse (gas X a A) +
        ∑ j ∈ A, p j * covariance X a q A (X j) =
      (∑ i ∈ A, b i * avoid X a A (X i)) +
        ∑ j ∈ A, ∑ i ∈ A, p j * q i * pairKernel X a A (X j) (X i) := by
  rw [log_insertion X a b A hx]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [covariance_pairs X a q A (X j) hx, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end XuGap.Sprint23
#print axioms XuGap.Sprint23.insertion_sum
#print axioms XuGap.Sprint23.log_insertion
#print axioms XuGap.Sprint23.pairKernel
#print axioms XuGap.Sprint23.covariance_pairs
#print axioms XuGap.Sprint23.contact
#print axioms XuGap.Sprint23.split_mixed
