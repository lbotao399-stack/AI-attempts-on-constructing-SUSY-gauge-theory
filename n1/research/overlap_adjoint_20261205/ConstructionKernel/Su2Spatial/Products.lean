import Su2Spatial.Completion

/-! Approximate the first operand, bound that fixed approximant, then approximate the second operand. No commutation of source factors is used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {J : Type} {L : Filter J} {s : J → FixedRegulator}

theorem small_product {u v M ε : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M)
    (h : u < ε/(M+1)) (hv : v ≤ M) : u*v < ε := by
  have he := (lt_div_iff₀ (by positivity : 0 < M+1)).mp h
  rw [mul_add,mul_one] at he
  exact (mul_le_mul_of_nonneg_left hv hu).trans_lt
    (lt_of_le_of_lt (le_add_of_nonneg_right hu) he)

theorem uniformLimit.mul (h : uniformLimit L s m P) (g : uniformLimit L s m Q)
    (hs : controlledCells L s m) : uniformLimit L s m (P*Q) := by
  refine ⟨fun r => (h.finite r).mul (g.finite r),?_⟩
  intro ε hε
  obtain ⟨N,hN,hq⟩ := g.bound hs
  obtain ⟨b,X,hX,hx⟩ := h.near ((ε/2)/(N+1)) (by positivity)
  obtain ⟨M,hM,hm⟩ := hs hX
  obtain ⟨d,Y,hY,hy⟩ := g.near ((ε/2)/(M+1)) (by positivity)
  refine ⟨max b d,X*Y,(hX.mono (le_max_left _ _)).mul (hY.mono (le_max_right _ _)),?_⟩
  filter_upwards [hx,hy,hq,hm] with j hi hj hk hl
  have f := h.finite (s j)
  have f' := g.finite (s j)
  have x := hX.spatial.finite (s j) m
  have y := hY.spatial.finite (s j) m
  have u := (test_mul (f.sub x) f').trans_lt (small_product (test_nonneg _ _ _) hN hi hk)
  have v := test_mul x (f'.sub y)
  rw [mul_comm (testNorm _ _ (X _))] at v
  have w := v.trans_lt (small_product (test_nonneg _ _ _) hM hj hl)
  have a := test_triangle ((f.sub x).mul f') (x.mul (f'.sub y))
  conv_lhs at a => rw [sub_mul,mul_sub,sub_add_sub_cancel]
  exact a.trans_lt ((add_lt_add u w).trans_eq (add_halves ε))

theorem uniformLimit.reflect (h : uniformLimit L s m P) :
    uniformLimit L s m (fun r => reflected r (P r)) := by
  refine ⟨fun r => reflected_finite (h.finite r),?_⟩
  intro ε hε
  obtain ⟨b,X,hX,hx⟩ := h.near ε hε
  refine ⟨b+1,_,hX.reflection,?_⟩
  filter_upwards [hx] with j hj
  rw [← reflected_sub,reflected_isometry]
  exact hj

theorem uniformLimit.time (h : uniformLimit L s m P) (t : ℤ) :
    uniformLimit L s m (fun r => timeShift r t (P r)) := by
  refine ⟨fun r => (time_preserves _ _ _).mpr (h.finite r),?_⟩
  intro ε hε
  obtain ⟨b,X,hX,hx⟩ := h.near ε hε
  refine ⟨b+t.natAbs,_,hX.time t,?_⟩
  filter_upwards [hx] with j hj
  have he : timeShift (s j) t (P (s j)) - timeShift (s j) t (X (s j)) =
      timeShift (s j) t (P (s j) - X (s j)) := by
    funext U
    simp only [timeShift,moveSource,Pi.sub_apply,map_sub]
  rw [he,time_isometry]
  exact hj

end Thermal.Su2Construction
end
