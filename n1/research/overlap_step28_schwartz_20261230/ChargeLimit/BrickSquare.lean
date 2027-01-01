import ChargeLimit.BrickAverage

/-! Second moments at arbitrary fine coordinates and on the twelve entries of a plaquette. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)

lemma Region.site (R : Region L r β) (x : Index N) :
    avg r β (fun u => embed N u x ^ 2) ≤ 1024/β := by
  by_cases hx : x.1 ∈ range (TreeHaar.reserved N)
  · simp only [free _ x hx,show (0:ℝ)^2 = 0 by norm_num,R.const]
    exact div_nonneg (by norm_num) R.beta.le
  obtain ⟨i,rfl⟩ := FreeHessian.complete x hx
  simp only [embedded]
  exact R.square i

def visible (f : Face N) : Flat N →L[ℝ] Box :=
  (readL f).toContinuousLinearMap ∘L embed N

lemma visible_apply (f : Face N) (u : Flat N) : visible f u = read f (embed N u) := rfl

lemma local_square (z : Box) : ‖z‖^2 ≤ ∑ i : Fin 4 × Fin 3, (z i.1 i.2)^2 := by
  let t := ∑ i : Fin 4 × Fin 3, (z i.1 i.2)^2
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : ‖z‖ ≤ Real.sqrt t := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun j : Fin 4 × Fin 3 =>
      (z j.1 j.2)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (i,a)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (Real.sq_sqrt ht)

lemma Region.face (R : Region L r β) (f : Face N) :
    avg r β (fun u => ‖visible f u‖^2) ≤ 12288/β := by
  let F := fun (j : Fin 4 × Fin 3) (u : Flat N) => (visible f u j.1 j.2)^2
  have hf (j) : Regular r (F j) := by intro u _; unfold F; fun_prop
  have hs : Regular r (fun u => ∑ j, F j u) :=
    fun u hu => tendsto_finsetSum _ fun j _ => hf j u hu
  apply (le_abs_self _).trans
  apply (R.dominated (F:=fun u => ‖visible f u‖^2) (fun _ _ =>
    (visible f).continuous.continuousAt.norm.pow _) hs
    (fun u _ => by rw [abs_of_nonneg (sq_nonneg _)]; exact local_square _)).trans
  rw [R.finite_sum _ (fun j _ => hf j)]
  have hh (j : Fin 4 × Fin 3) : avg r β (F j) ≤ 1024/β := R.site (slot f j.1,j.2)
  refine (Finset.sum_le_sum fun j _ => hh j).trans_eq ?_
  norm_num [Finset.sum_const,Fintype.card_prod]
  ring

end ChargeLimit.BoxLaw
