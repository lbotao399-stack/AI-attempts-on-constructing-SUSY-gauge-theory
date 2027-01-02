import Su2Spatial.SmearingTail

/-! Absolute summation stays in the norm closure. In particular further products, dressings and reflections can follow smearing. -/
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

theorem uniformLimit.sum {I : Type} (S : Finset I) (F : I → BoxTest)
    (h : ∀ i ∈ S, uniformLimit L s m (F i)) : uniformLimit L s m (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (cellTest.zero (b:=0)).close
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem uniformLimit.smear {F : Fin k → BoxTest} (h : ∀ i, uniformLimit L s m (F i))
    (hs : controlledCells L s m) {a : (Fin k → ℤ) → ℂ} (ha : Summable (fun t => ‖a t‖)) :
    uniformLimit L s m (fun r => smearTime r (fun i => F i r) a) := by
  classical
  let Y : BoxTest := fun r => smearTime r (fun i => F i r) a
  let X := fun t => (fun r => timeWord r (fun i => F i r) t : BoxTest)
  have hy : ∀ r, finiteTest r m (Y r) :=
    fun r => (smear_bound (fun i => (h i).finite r) ha).1
  refine ⟨hy,?_⟩
  intro ε hε
  choose B _ hb using fun i => (h i).bound hs
  have hv := eventually_all.mpr hb
  let M := ∏ i, B i
  have ht : Tendsto (fun S : Finset (Fin k → ℤ) =>
      ((∑' t, ‖a t‖) - ∑ t ∈ S, ‖a t‖) * M) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using
      ((ha.hasSum.const_sub (∑' t, ‖a t‖)).mul_const M)
  obtain ⟨S,hS⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  let W := ∑ t ∈ S, a t • X t
  have hw : uniformLimit L s m W :=
    uniformLimit.sum S _ (fun t _ => (uniformLimit.times h hs t).smul _)
  obtain ⟨d,Q,hQ,hq⟩ := hw.near _ (half_pos hε)
  refine ⟨d,Q,hQ,?_⟩
  filter_upwards [hv,hq] with j hj hj'
  have he : testNorm (s j) m (Y (s j) - W (s j)) < ε/2 := by
    dsimp only [Y,W]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    refine (time_tail (fun i => (h i).finite (s j)) ha S).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun i _ => test_nonneg _ _ _) (fun i _ => hj i))
      (sub_nonneg.mpr (ha.sum_le_tsum S fun i _ => norm_nonneg _))) hS
  have hx := test_triangle ((hy (s j)).sub (hw.finite _))
    ((hw.finite _).sub (hQ.spatial.finite _ m))
  conv_lhs at hx => rw [sub_add_sub_cancel]
  exact hx.trans_lt ((add_lt_add he hj').trans_eq (add_halves ε))

end Thermal.Su2Construction
end
