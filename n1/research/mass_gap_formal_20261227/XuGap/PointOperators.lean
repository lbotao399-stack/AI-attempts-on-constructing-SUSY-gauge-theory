import XuGap.PointForm

/-!
# Actual bounded operators representing finite-energy matrix elements

A form is reconstructed on an arbitrary pair of finite energy inputs.
The two input bands need not have equal endpoints. The proof uses
only the original blocks and the resolution of the form by those blocks.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup D] [Module ℂ D] {E : EnergyPieces D H} {n m : ℕ}
  (F : PointForm E) (a : EnergyInput E n) (b : EnergyInput E m)

def EnergyInput.component (k : ℕ) : H →L[ℂ] H :=
  ((E.piece k).comp a.includeBand).mkContinuous 1 fun v => (a.contract k v).trans_eq
    (one_mul _).symm

theorem PointForm.resolve_input (x : Momentum) (u v : H) :
    F.read x (a.includeBand u) (b.includeBand v) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m,
        ⟪a.component j u,F.block x j k (b.component k v)⟫_ℂ := by
  refine tendsto_nhds_unique (F.resolve x _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m] with l hnl hml
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono hnl) ?_)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_subset (Finset.range_mono hml) ?_
    intro k _ h
    change ⟪a.component j u,F.block x j k (E.piece k (b.includeBand v))⟫_ℂ = 0
    rw [b.outside k (not_lt.mp (Finset.mem_range.not.mp h)),map_zero,inner_zero_right]
  · intro j _ h
    dsimp only
    simp [a.outside j (not_lt.mp (Finset.mem_range.not.mp h))]

variable [CompleteSpace H]

def PointForm.op (x : Momentum) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m,
    ContinuousLinearMap.adjoint (a.component j) * F.block x j k * b.component k

theorem PointForm.op_element (x : Momentum) (u v : H) :
    ⟪u,F.op a b x v⟫_ℂ = F.read x (a.includeBand u) (b.includeBand v) := by
  rw [F.resolve_input]
  simp only [PointForm.op,ContinuousLinearMap.sum_apply,inner_sum,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]

theorem PointForm.op_bound (x : Momentum) :
    ‖F.op a b x‖ ≤ 4 * F.C * (1+(n:ℝ))^(F.m+2) * (1+(m:ℝ))^(F.m+2) := by
  have h := F.nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rcases eq_or_ne (F.op a b x v) 0 with hz | hz
  · rw [hz,norm_zero]
    positivity
  let u := F.op a b x v
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  have hh := (F.bound x (a.includeBand u) (b.includeBand v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (a.bound _ u) (by positivity))
      (b.bound _ v) (apply_nonneg _ _) (by positivity))
  rw [← F.op_element] at hh
  change ‖⟪u,u⟫_ℂ‖ ≤ _ at hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _)] at hh
  change ‖u‖ * ‖u‖ ≤ _ * (_ * ‖v‖)
  exact (show ‖u‖ * ‖u‖ = ‖u‖^2 by ring).trans_le (hh.trans_eq (by unfold u; ring))

#print axioms XuGap.PointForm.resolve_input
#print axioms XuGap.PointForm.op_element
#print axioms XuGap.PointForm.op_bound

end XuGap
