import Su2Mass.Convergence

/-! All original source components, in slotOrder and with their own gauge events. The sum takes absolute values before Haar integration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem coordinate_test (r : FixedRegulator) (I : Finset (Fin (slotCount r.geometry.n))) :
    Presentation r 1 (coordinateWord r I) 1 := by
  let f : Fin I.card → r.slots → ℂ := fun j =>
    Pi.single ((slotOrder r.geometry.n).symm ((I.orderEmbOfFin rfl) j)) 1
  have h := Presentation.word (r:=r) (μ:=1) (fun _ => 1) (fun _ => f) 1 (fun _ => 1)
    measurable_const measurable_const zero_le_one (fun _ => zero_le_one)
    (fun _ _ => (norm_one (α:=ℂ)).le) (fun _ _ j => (slot_length _).le)
  simpa only [inv_one,Real.sqrt_one,one_mul,Finset.prod_const_one] using h

theorem coefficient_array (r : FixedRegulator)
    (S : Finset (Fin (slotCount r.geometry.n)) → Set r.gaugeConfig) :
    (∑ I, massVariation r (coordinateWord r I) (S I)) ≤
      1 / (r.geometry.n:ℝ)^r.geometry.n := by
  apply le_trans _ (temporary_bounds r).2.2.2
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun I => massVariation r (coordinateWord r I) (S I))
    (massPrice r * temporaryMass r) fun I _ => by
      have ht := coordinate_test r I
      apply (event_variation (S I) ⟨1,ht⟩).2.trans
      rw [sub_zero,abs_of_pos (temporary_bounds r).1]
      exact mul_le_of_le_one_right (mul_nonneg (price_nonnegative r) (temporary_interval r).1)
        (presentation_bounds ht)
  simpa only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using h

theorem array_limit (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (S : ∀ j, Finset (Fin (slotCount (R j).geometry.n)) → Set (R j).gaugeConfig) :
    Tendsto (fun j => ∑ I, massVariation (R j) (coordinateWord (R j) I) (S j I)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (inverse_mesh R hn)
    (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (fun j => coefficient_array (R j) (S j))

end XuGap.Su2Construction
end
