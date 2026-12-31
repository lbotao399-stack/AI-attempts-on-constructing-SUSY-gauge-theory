import ChargeLimit.TailShell
import ChargeLimit.TailSeriesMass

/-! A period-independent sum of exponentials with any center on the
torus. The constant includes the spin and adjoint color multiplicities. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

lemma count (x : Lattice N) (d : ℕ) :
    ((shell x d).card:ℝ) ≤ 192 * ((d:ℝ)+1)^4 := by
  have k : ((shell x d).card : ℝ) ≤ (2*(d:ℝ)+1)^4 * 12 := by
    exact_mod_cast shell_card x d
  refine k.trans ?_
  calc
    _ ≤ (2*((d:ℝ)+1))^4 * 12 := by gcongr; linarith
    _ = _ := by ring

lemma fee (x : Lattice N) (d : ℕ) :
    ∑ p ∈ shell x d, ray (distance p.1 x) ≤ allowance d := by
  have h : ∑ p ∈ shell x d, ray (distance p.1 x) = ∑ _p ∈ shell x d, ray d :=
    Finset.sum_congr rfl (fun p hp => congrArg ray (Finset.mem_filter.mp hp).2)
  rw [h,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count x d) (ray_pos _).le

theorem sum_ray (x : Lattice N) : ∑ p : Component N, ray (distance p.1 x) ≤ total := by
  let f := fun p : Component N => distance p.1 x
  let S := Finset.univ.image f
  have h (i) (hi : i ∈ Finset.univ) : f i ∈ S := Finset.mem_image_of_mem f hi
  rw [← Finset.sum_fiberwise_of_maps_to h]
  exact (Finset.sum_le_sum (s:=S) (fun d _ => fee x d)).trans
    (radial.sum_le_tsum S (fun d _ => allowance_nonneg d))

theorem sum_subset (x : Lattice N) (B : Finset (Component N)) :
    ∑ p ∈ B, ray (distance p.1 x) ≤ total :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
    (ray_pos _).le)).trans (sum_ray x)

end ChargeLimit.Tail
