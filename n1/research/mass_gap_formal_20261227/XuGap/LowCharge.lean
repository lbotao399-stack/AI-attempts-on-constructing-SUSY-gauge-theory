import XuGap.LowComponent

/-!
# A charge on either parity supplies another half power of energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {p q : Bool} {u : WeylPair} {v w : V} {Δ Γ E K : ℝ}
    (d : LowComponent C p v Δ) (hu : spinRay u 0 = 1)

omit [CompleteSpace H] in
theorem half_charge {Q A : H →L[ℂ] H} (p : Bool) (he : 0 < E)
    (hq : ‖Q‖ ≤ 2*Real.sqrt E) (h : ‖A‖ ≤ K*E^Δ) :
    ‖bandAct Q p A‖ ≤ 4*K*E^(Δ+1/2) := by
  refine (rotated_norm Q A p).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) h
      (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add he,← Real.sqrt_eq_rpow]
  ring

include d hu in
theorem LowComponent.left :
    LowComponent C (!p) (F.leftHook.q u v) (Δ+1/2) := by
  obtain ⟨K,h⟩ := d.low
  refine ⟨d.parity.polarQ _,add_nonneg d.weight (by norm_num),4*K,fun E he hh => ?_⟩
  rw [C.polar_Q d.parity.1 _ he.le]
  exact half_charge p he (Z.spin_cost he.le hu).1 (h _ he hh)

include d hu in
theorem LowComponent.right :
    LowComponent C (!p) (F.rightHook.q (conj u) v) (Δ+1/2) := by
  obtain ⟨K,h⟩ := d.low
  refine ⟨d.parity.polarBar _,add_nonneg d.weight (by norm_num),4*K,fun E he hh => ?_⟩
  rw [C.polar_bar d.parity.1 _ he.le,starRingEnd_self_apply]
  exact half_charge p he (Z.spin_cost he.le hu).2 (h _ he hh)

#print axioms XuGap.half_charge
#print axioms XuGap.LowComponent.left
#print axioms XuGap.LowComponent.right

end XuGap
