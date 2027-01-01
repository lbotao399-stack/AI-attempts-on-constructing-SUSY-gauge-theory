import ChargeLimit.NearRay.Angular

/-! Apply the grid pointwise to two densities. No measurable selector is required. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
open Bulk (count)
open Fluctuation (pf)
open FlatDet (reference)
variable {N : ℕ+} {E : Type} [Fintype E] {t r J a b C : ℝ}
  {u : Space E} {W : LocalHaar.Window} {D n j : ℕ} {H : Disk}
  {f g : GaugeField N → ℝ}

def lift (f : GaugeField N → ℝ) (u : Space (Edge N)) := cosines u * f (put u)

lemma lift_cont (hf : Continuous f) : Continuous (lift f) :=
  (LocalHaar.cosines_cont _).mul (hf.comp (LocalHaar.put_cont _))

lemma lift_nn (hf : ∀ V, 0 ≤ f V) (u : Space (Edge N)) : 0 ≤ lift f u :=
  mul_nonneg (positive _) (hf _)

structure Test (N : ℕ+) (a r C : ℝ) (D : ℕ) (f g : GaugeField N → ℝ) : Prop where
  source : Continuous f
  target : Continuous g
  nonneg : ∀ V, 0 ≤ f V
  good : ∀ V, 0 ≤ g V
  small : ∀ X : Space (Edge N), ‖X‖ ≤ a → f (put X) ≠ 0 → ‖X‖ ≤ r
  shift : ∀ X : Space (Edge N), ‖X‖ ≤ r → ∀ t : ℝ, 1-1/((D:ℝ)+1) ≤ t → t ≤ 1 →
    f (put X) * pf (put (t • X)) ≤ C * g (put (t • X))

lemma Test.bound (T : Test N a r C D f g) (hd : 0 < D) (hr : r ≤ H.radius)
    (ha : a ≤ 1) (hc : 0 ≤ C) (X : Space (Edge N)) (hx : ‖X‖ ≤ a) :
    reference (opposite N) 0 * lift f X ≤ factor D (steps H N r) * C *
      ∑ j ∈ Finset.range (steps H N r), lift g (turn D (steps H N r) j • X) := by
  have hp := (factor_pos hd (steps H N r)).le
  by_cases hf : f (put X) = 0
  · rw [lift,hf,mul_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hp hc) (Finset.sum_nonneg fun _ _ => lift_nn T.good _)
  have hs := T.small X hx hf
  refine (mul_le_mul_of_nonneg_right (grid H hd hs hr) (lift_nn T.nonneg X)).trans ?_
  rw [mul_comm _ (lift f X),mul_left_comm,mul_assoc (factor _ _) C]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hm := T.shift X hs _ (bounds hd hj').1 (bounds hd hj').2
  rw [lift,lift,mul_assoc,mul_left_comm C]
  exact (mul_le_mul_of_nonneg_left hm (positive _)).trans
    (mul_le_mul_of_nonneg_right (jacobian (angle hd hj') (hx.trans ha))
      (mul_nonneg hc (T.good _)))

end ChargeLimit.NearRay
