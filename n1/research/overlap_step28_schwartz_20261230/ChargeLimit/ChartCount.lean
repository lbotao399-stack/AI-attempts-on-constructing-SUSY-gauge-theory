import ChargeLimit.ChartEntries

/-! Each fine component enters six active squares, including at the smallest positive coarse period. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

def sq (X : Field N) := ∑ i, X i ^ 2
def inner (X Y : Field N) := ∑ i, X i * Y i
def portion (p : Face N) (X : Field N) :=
  ∑ i, if p ∈ Force.incident i.1 then X i ^ 2 else 0

lemma nonneg (X : Field N) : 0 ≤ sq X := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mass (X : Field N) : Forest.mass (links X) = sq X := by
  simp only [Forest.mass,Whitney.edgeMass,Whitney.mass,links,sq,Fintype.sum_prod_type]
  rw [Finset.sum_comm (f:=fun (a : Fin 3) i => ∑ x, X ((x,i),a) ^ 2)]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma portion_nonneg (p : Face N) (X : Field N) : 0 ≤ portion p X := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

lemma each (X : Field N) {p : Face N} (hp : p ∈ faces N) :
    ‖here p X‖^2 ≤ portion p X := by
  have hl : ‖read p X‖ ≤ Real.sqrt (portion p X) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
    have hi : p ∈ Force.incident (slot p i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2,hit p i⟩
    have hd : (read p X i a)^2 ≤ portion p X := by
      have h := Finset.single_le_sum (f:=fun j : Index N =>
          if p ∈ Force.incident j.1 then X j ^ 2 else 0)
        (fun j _ => by split <;> positivity) (Finset.mem_univ (slot p i,a))
      rw [if_pos hi] at h
      exact h
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hd
  rw [here_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (Real.sq_sqrt (portion_nonneg _ _)).le

theorem incidence (X : Field N) : (∑ p ∈ faces N, ‖here p X‖^2) ≤ 6 * sq X := by
  refine (Finset.sum_le_sum fun p hp => each X hp).trans ?_
  rw [sq,Finset.mul_sum]
  simp only [portion]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_filter,Force.filter,Finset.sum_const,Force.six_faces,nsmul_eq_mul,Nat.cast_ofNat])

end ChargeLimit.Chart
