import ChargeLimit.MomentCluster

/-! Linear independence of distinct ergodic moment lists. A linear
relation on all words is stable under multiplication of each weight
by any one of its word values. Repeated subtraction then isolates an
arbitrary class of equal moments. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
open Physical

variable {ι : Type} [Fintype ι] {D : ι → Data} {p : ι → ℂ}

def NullWeights (D : ι → Data) (p : ι → ℂ) : Prop :=
  ∀ w, ∑ i, p i * (D i).moment w = 0

namespace NullWeights
variable (hs : ∀ i, BasicData (D i)) (h : NullWeights D p)
include hs h

theorem multiply (v : Word) : NullWeights D (fun i => p i * (D i).moment v) := by
  intro u
  have ht := tendsto_finsetSum Finset.univ (fun i _ => ((hs i).cluster v u).const_mul (p i))
  have he (n : ℕ) : ∑ i, p i * clusterValue (D i).moment v u n = 0 := by
    unfold clusterValue
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => ((hs i).spread_integrable v u n).const_mul (p i))]
    have hz (x : X) : ∑ i, p i * spread (D i).moment v u n x = 0 := by
      simp only [spread,mul_left_comm (p _) (Cells.tile standard x),← Finset.mul_sum,h (joined (Spectral.Rep.wide n x) v u),mul_zero]
    simp_rw [hz]
    exact integral_zero _ _
  simp only [mul_assoc]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

theorem subtract (v : Word) (z : ℂ) :
    NullWeights D (fun i => p i * ((D i).moment v - z)) := by
  intro u
  have he := h.multiply hs v u
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,he,mul_comm (p _) z,
    mul_assoc z,← Finset.mul_sum,h u,mul_zero,sub_zero]

open Classical in
theorem isolate (t : Word → ℂ) : ∑ i, (if (D i).moment = t then p i else 0) = 0 := by
  suffices ∀ s : Finset ι, (∀ i, (D i).moment ≠ t → p i ≠ 0 → i ∈ s) →
      ∑ i, (if (D i).moment = t then p i else 0) = 0 from
    this Finset.univ (fun i _ _ => Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on generalizing p with
  | empty =>
    intro he
    refine Eq.trans ?_ (h [])
    apply Finset.sum_congr rfl
    intro i _
    rw [(hs i).numbers.unit,mul_one]
    split
    · rfl
    · exact (not_ne_iff.mp (fun hn => Finset.notMem_empty i (he i (by assumption) hn))).symm
  | @insert i s _ ih =>
    intro he
    by_cases ht : (D i).moment = t
    · apply ih h
      intro j hj hp
      exact (Finset.mem_insert.mp (he j hj hp)).resolve_left (by rintro rfl; exact hj ht)
    obtain ⟨v,hv⟩ := Function.ne_iff.mp ht
    let z := (D i).moment v
    have hz : t v - z ≠ 0 := sub_ne_zero.mpr hv.symm
    have hu := ih (h.subtract hs v z) (fun j hj hp => by
      have hn : p j ≠ 0 := left_ne_zero_of_mul hp
      exact (Finset.mem_insert.mp (he j hj hn)).resolve_left (by rintro rfl; simp [z] at hp))
    apply mul_right_cancel₀ hz
    rw [zero_mul,Finset.sum_mul]
    refine Eq.trans ?_ hu
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (D j).moment = t
    · rw [if_pos hj,if_pos hj,hj]
    · rw [if_neg hj,if_neg hj,zero_mul]

end NullWeights
end ChargeLimit.Ordered
