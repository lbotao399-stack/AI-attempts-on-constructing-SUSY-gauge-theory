import LocalBounds.Joint
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The full translation derivative from the bounded bands

Uniform convergence is in the derivative norm on spacetime, evaluated
at a fixed core vector. No operator norm limit of the unbounded
generators is taken. This is the differentiability needed in D.2.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Hook Compose

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Compose.tangent (w : I → H) : X →L[ℝ] H :=
  ∑ i, (ContinuousLinearMap.proj i : X →L[ℝ] ℝ).smulRight (w i)

private theorem expansion (T : X →L[ℝ] H) (x : X) : T x = ∑ i, x i • T (e i) := by
  have h : (∑ i, x i • e i) = x := by
    ext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  simpa only [map_sum,map_smul] using congrArg T h.symm

theorem Compose.tangent_apply (w : I → H) (x : X) : tangent w x = ∑ i, x i • w i := by
  simp only [tangent,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

private theorem tangent_axis (w : I → H) (i : I) : tangent w (e i) = w i := by
  rw [tangent_apply]
  simp [e,Pi.single_apply,ite_smul]

private theorem axis_bound (T : X →L[ℝ] H) : ‖T‖ ≤ ∑ i, ‖T (e i)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  rw [expansion T x,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

/-- The Cartesian derivatives on the approximate bands converge
uniformly in the translation because the group is contractive. -/
theorem Compose.derivative_limit (U : X → Op H) (un : ∀ x, ‖U x‖ ≤ 1)
    (f : ℕ → X → H) (g : X → H)
    (diff : ∀ n, Differentiable ℝ (f n))
    (point : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (w : ℕ → I → H) (v : I → H)
    (lim : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (v i)))
    (axis : ∀ n x i, HasLineDerivAt ℝ (f n) (U x (w n i)) x (e i)) (x : X) :
    HasFDerivAt g (((U x).restrictScalars ℝ).comp (tangent v)) x := by
  let h := fun x => ((U x).restrictScalars ℝ).comp (tangent v)
  let k := fun n => fderiv ℝ (f n)
  have bound (n : ℕ) (y : X) : dist (h y) (k n y) ≤ ∑ i, ‖v i - w n i‖ := by
    rw [dist_eq_norm]
    refine (axis_bound _).trans (Finset.sum_le_sum fun i _ => ?_)
    have id : k n y (e i) = U y (w n i) :=
      ((diff n y).hasFDerivAt.hasLineDerivAt (e i)).unique (axis n y i)
    rw [ContinuousLinearMap.sub_apply,id]
    change ‖U y (tangent v (e i)) - U y (w n i)‖ ≤ _
    rw [tangent_axis,← map_sub]
    exact ((U y).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (un y) (norm_nonneg _)).trans (one_mul _).le)
  have small : Tendsto (fun n => ∑ i, ‖v i - w n i‖) atTop (𝓝 0) := by
    have one (i : I) : Tendsto (fun n => ‖v i - w n i‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := v i) |>.sub (lim i)).norm
    simpa using tendsto_finset_sum Finset.univ (fun i _ => one i)
  have uniform : TendstoUniformly k h atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [small.eventually (gt_mem_nhds he)] with n hn
    exact fun y => (bound n y).trans_lt hn
  exact hasFDerivAt_of_tendstoUniformly uniform (fun n y => (diff n y).hasFDerivAt) point x

/-- A spectral cutoff on the left of the finite right factor suffices.
The derivative acts on an arbitrary core vector, with the signs of
the actual right translations of the field arguments. -/
theorem Compose.strong_derivative (U : X → Op H) (un : ∀ x, ‖U x‖ ≤ 1)
    (group : ∀ x y, U (x+y) = U x * U y)
    (P : ℝ → Op H) (exhaust : ∀ v, Tendsto (fun n : ℕ => P n v) atTop (𝓝 v))
    (tr : ℝ → Translations H)
    (right : ∀ b, 0 < b → ∀ x u, P b ((tr b).R x u) = U x (P b u))
    (v : H) (w : I → H)
    (gen : ∀ b, 0 < b → ∀ i, ∃ W : Op H,
      HasLineDerivAt ℝ (tr b).R W 0 (e i) ∧ P b (W v) = P b (w i)) (x : X) :
    HasFDerivAt (fun y => U y v) (((U x).restrictScalars ℝ).comp (tangent w)) x := by
  let b (n : ℕ) : ℝ := ↑(n+1)
  have hb (n) : 0 < b n := by unfold b; positivity
  let get : Op H →L[ℝ] H := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
  let J (n : ℕ) := ((P (b n)).restrictScalars ℝ).comp get
  let f (n : ℕ) (y : X) := U y (P (b n) v)
  have hf (n : ℕ) : f n = (J n) ∘ (tr (b n)).R :=
    funext fun y => (right (b n) (hb n) y v).symm
  have htop (z : H) : Tendsto (fun n => P (b n) z) atTop (𝓝 z) :=
    (exhaust z).comp (tendsto_add_atTop_nat 1)
  refine derivative_limit U un f _ ?_ ?_ (fun n i => P (b n) (w i)) w
    (fun i => htop (w i)) ?_ x
  · intro n
    rw [hf]
    exact (J n).differentiable.comp (tr (b n)).diffR
  · intro y
    exact ((U y).continuous.tendsto v).comp (htop v)
  · intro n y i
    obtain ⟨W,hW,hv⟩ := gen _ (hb n) i
    have origin : HasLineDerivAt ℝ (f n) (P (b n) (w i)) 0 (e i) := by
      rw [hf,← hv]
      unfold HasLineDerivAt at hW ⊢
      exact (J n).hasFDerivAt.comp_hasDerivAt 0 hW
    unfold HasLineDerivAt at origin ⊢
    have h := ((U y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) origin
    simpa only [f,Function.comp_def,zero_add,group,ContinuousLinearMap.mul_apply] using h

#print axioms XuGap.Compose.tangent_apply
#print axioms XuGap.Compose.derivative_limit
#print axioms XuGap.Compose.strong_derivative
end XuGap
