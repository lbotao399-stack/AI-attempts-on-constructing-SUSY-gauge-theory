import SeaGeometry.Roster

/-! Assembly at the given residual stage. The signed estimates are needed only at color zero, before any multiplier on the draw. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {ι κ : Type*} {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {T : Roster s.reference.geometry.n ι κ}
    {r B : ℕ} {P W d : ℝ}

include hs in
theorem price_identity (hk : Function.Injective T.key) :
    budget s (assembled T) =
      ∑ i ∈ T.roots, ‖T.outer i‖^2 *
        budget s (packet ((T.key i).1,0) (T.within i) (T.inner i) (T.ways i)) := by
  let f : ι → Family s := fun i => packet (T.key i) (T.within i) (T.inner i) (T.ways i)
  have hc : ∀ i, Continuous (f i) := fun i => packet_cont (k:=T.key i) _ _ _
  unfold assembled
  rw [price_orthogonal hs T.roots hk T.outer hc
    (fun i => packet_root (k:=T.key i) (T.within i) (T.inner i) (T.ways i))]
  exact Finset.sum_congr rfl fun i _ => congrArg (‖T.outer i‖^2 * ·)
    (packet_price hs (T.key i).1 (T.key i).2 (T.within i) (T.inner i) (T.ways i))

include hs in
theorem finite_price (h : Plan T B W s.reference.spacing)
    (hP : 0 ≤ P) (hr : 4 ≤ r) (hp : ListBounds s T r P) :
    budget s (assembled T) ≤ (W * s.reference.spacing) *
      cap s.reference.geometry.n B (r * depth s.reference.spacing)
        P (P*s.reference.spacing^8) := by
  rw [price_identity hs h.labels]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.weight (cap_nonneg _ _ _ _ (by positivity)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (one_root hs (hp i hi) hP hr (h.lifts i hi) (h.sites i hi) (h.budget i hi) 0)
    (sq_nonneg _)

include hs in
theorem price (h : Plan T B W s.reference.spacing)
    (hP : 0 ≤ P) (hr : 4 ≤ r) (hp : ListBounds s T r P)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d) :
    budget s (assembled T) ≤ W * envelope B r P d s.reference.spacing := by
  have ha := s.reference.spacing_pos
  have hw : 0 ≤ W := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans h.weight) ha
  refine (finite_price hs h hP hr hp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rescale ha h₁ hd hP B r) hw

#print axioms XuGap.SeaGeometry.price_identity
#print axioms XuGap.SeaGeometry.finite_price
#print axioms XuGap.SeaGeometry.price

end XuGap.SeaGeometry
